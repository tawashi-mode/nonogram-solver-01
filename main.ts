// Nonogram solver for make.fun's "Build the best nonogram solver" bounty (Node 22, plain JavaScript, nothing to install).
// Each puzzle is line solved exactly (a dynamic programme over the placements of every row's and column's blocks) and
// probed (each unknown cell tried both ways under line solving), then what is left goes to a CDCL SAT solver over an
// order encoding of the puzzle. The work is counted in solver steps and shared across the set by a fixed rule, never by
// the clock, so two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function parsePuzzle(text) {
  const lines = text.split('\n').map((s) => s.trim());
  const [w, h] = lines[0].split(/\s+/).map(Number);
  const clue = (s) => (s ?? '').split(/\s+/).filter((x) => x !== '').map(Number).filter((x) => x > 0);
  const rows = [];
  const cols = [];
  for (let y = 0; y < h; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < w; x++) cols.push(clue(lines[1 + h + x]));
  return { w, h, rows, cols };
}

function cluesOfLine(arr) {
  const out = [];
  let run = 0;
  for (let i = 0; i < arr.length; i++) {
    if (arr[i] === 1) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(p, grid) {
  const eq = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
  for (let y = 0; y < p.h; y++) {
    const a = [];
    for (let x = 0; x < p.w; x++) a.push(grid[y * p.w + x]);
    if (!eq(cluesOfLine(a), p.rows[y])) return false;
  }
  for (let x = 0; x < p.w; x++) {
    const a = [];
    for (let y = 0; y < p.h; y++) a.push(grid[y * p.w + x]);
    if (!eq(cluesOfLine(a), p.cols[x])) return false;
  }
  return true;
}

function gridText(p, grid) {
  let s = '';
  for (let y = 0; y < p.h; y++) {
    for (let x = 0; x < p.w; x++) s += grid[y * p.w + x] === 1 ? '#' : '.';
    s += '\n';
  }
  return s;
}

// ---------------------------------------------------------------------------------------------------------------
// Line solving and probing of one puzzle. val[v]: -1 unknown, 1 filled, 0 empty; the trail holds literals 2v (filled)
// and 2v+1 (empty).

const NO_CONFLICT = -1;

class Solver {
  constructor(p) {
    this.p = p;
    const W = p.w;
    const H = p.h;
    const n = W * H;
    this.n = n;
    const nl = H + W;
    this.nl = nl;
    this.lineCells = [];
    this.lineClue = [];
    let maxLen = 0;
    let maxK = 0;
    for (let y = 0; y < H; y++) {
      const c = new Int32Array(W);
      for (let x = 0; x < W; x++) c[x] = y * W + x;
      this.lineCells.push(c);
      this.lineClue.push(Int32Array.from(p.rows[y]));
    }
    for (let x = 0; x < W; x++) {
      const c = new Int32Array(H);
      for (let y = 0; y < H; y++) c[y] = y * W + x;
      this.lineCells.push(c);
      this.lineClue.push(Int32Array.from(p.cols[x]));
    }
    for (let l = 0; l < nl; l++) {
      maxLen = Math.max(maxLen, this.lineCells[l].length);
      maxK = Math.max(maxK, this.lineClue[l].length);
    }
    this.rowOf = new Int32Array(n);
    this.colOf = new Int32Array(n);
    this.posInRow = new Int32Array(n);
    this.posInCol = new Int32Array(n);
    for (let v = 0; v < n; v++) {
      this.rowOf[v] = Math.floor(v / W);
      this.colOf[v] = H + (v % W);
      this.posInRow[v] = v % W;
      this.posInCol[v] = Math.floor(v / W);
    }
    // line-solver buffers
    const K1 = maxK + 1;
    this.fBuf = new Uint8Array((maxLen + 2) * K1);
    this.gBuf = new Uint8Array((maxLen + 2) * K1);
    this.lv = new Int8Array(maxLen + 1);
    this.emp = new Int32Array(maxLen + 2);
    this.diff = new Int32Array(maxLen + 2);
    this.canE = new Uint8Array(maxLen + 1);
    this.canF = new Uint8Array(maxLen + 1);
    // assignment
    this.val = new Int8Array(n).fill(-1);
    this.level = new Int32Array(n);
    this.reason = new Int32Array(n).fill(-1);
    this.trailPos = new Int32Array(n);
    this.trail = new Int32Array(n);
    this.trailLen = 0;
    this.qhead = 0;
    this.trailLim = [];
    // lines queue
    this.lineDirty = new Uint8Array(nl);
    this.lineQ = new Int32Array(nl);
    this.lqHead = 0;
    this.lqLen = 0;
    // stats and control
    this.work = 0;
    for (let l = 0; l < nl; l++) this.pushLine(l);
  }

  // ---- lines queue
  pushLine(l) {
    if (this.lineDirty[l]) return;
    this.lineDirty[l] = 1;
    let t = this.lqHead + this.lqLen;
    if (t >= this.nl) t -= this.nl;
    this.lineQ[t] = l;
    this.lqLen++;
  }
  clearLines() {
    while (this.lqLen > 0) {
      this.lineDirty[this.lineQ[this.lqHead]] = 0;
      this.lqHead++;
      if (this.lqHead >= this.nl) this.lqHead = 0;
      this.lqLen--;
    }
  }

  // ---- assignment
  assign(v, b, r) {
    this.val[v] = b;
    this.level[v] = this.trailLim.length;
    this.reason[v] = r;
    this.trailPos[v] = this.trailLen;
    this.trail[this.trailLen++] = 2 * v + (b ? 0 : 1);
    this.pushLine(this.rowOf[v]);
    this.pushLine(this.colOf[v]);
  }
  backtrack(lvl) {
    if (this.trailLim.length <= lvl) return;
    const stop = this.trailLim[lvl];
    for (let t = this.trailLen - 1; t >= stop; t--) {
      const v = this.trail[t] >> 1;
      this.val[v] = -1;
    }
    this.trailLen = stop;
    this.qhead = stop;
    this.trailLim.length = lvl;
    this.clearLines();
  }

  // ---- line solving. Loads line l; returns false when no placement fits. Sets canE/canF when full is true.
  loadLine(l) {
    const cells = this.lineCells[l];
    const n = cells.length;
    const lv = this.lv;
    const val = this.val;
    for (let i = 0; i < n; i++) lv[i] = val[cells[i]];
    return n;
  }
  // Forward table over lv[0..n): f[i*K1+j] = first i cells explained by first j blocks.
  forward(n, clue) {
    const k = clue.length;
    const K1 = k + 1;
    const f = this.fBuf;
    const lv = this.lv;
    const emp = this.emp;
    emp[0] = 0;
    for (let i = 0; i < n; i++) emp[i + 1] = emp[i] + (lv[i] === 0 ? 1 : 0);
    f.fill(0, 0, (n + 1) * K1);
    f[0] = 1;
    this.work += n * K1;
    for (let i = 1; i <= n; i++) {
      const base = i * K1;
      const prev = base - K1;
      const canEmpty = lv[i - 1] !== 1;
      for (let j = 0; j <= k; j++) {
        if (canEmpty && f[prev + j]) {
          f[base + j] = 1;
          continue;
        }
        if (j > 0) {
          const s = i - clue[j - 1];
          if (s >= 0 && emp[i] === emp[s]) {
            if (s === 0) {
              if (j === 1) f[base + j] = 1;
            } else if (lv[s - 1] !== 1 && f[(s - 1) * K1 + j - 1]) f[base + j] = 1;
          }
        }
      }
    }
    return f[n * K1 + k] === 1;
  }
  // Full line solve: false when infeasible, else canE/canF set for i in [0,n).
  solveLine(n, clue) {
    if (!this.forward(n, clue)) return false;
    const k = clue.length;
    const K1 = k + 1;
    const f = this.fBuf;
    const g = this.gBuf;
    const lv = this.lv;
    const emp = this.emp;
    g.fill(0, 0, (n + 1) * K1);
    g[n * K1 + k] = 1;
    this.work += 2 * n * K1;
    for (let i = n - 1; i >= 0; i--) {
      const base = i * K1;
      const next = base + K1;
      const canEmpty = lv[i] !== 1;
      for (let j = k; j >= 0; j--) {
        if (canEmpty && g[next + j]) {
          g[base + j] = 1;
          continue;
        }
        if (j < k) {
          const e = i + clue[j];
          if (e <= n && emp[e] === emp[i]) {
            if (e === n) {
              if (j === k - 1) g[base + j] = 1;
            } else if (lv[e] !== 1 && g[(e + 1) * K1 + j + 1]) g[base + j] = 1;
          }
        }
      }
    }
    const canE = this.canE;
    const diff = this.diff;
    diff.fill(0, 0, n + 1);
    for (let i = 0; i < n; i++) {
      let ce = 0;
      if (lv[i] !== 1) {
        const b = i * K1;
        const b2 = b + K1;
        for (let j = 0; j <= k; j++) {
          if (f[b + j] && g[b2 + j]) {
            ce = 1;
            break;
          }
        }
      }
      canE[i] = ce;
    }
    for (let j = 0; j < k; j++) {
      const L = clue[j];
      for (let s = 0; s + L <= n; s++) {
        const e = s + L;
        if (emp[e] !== emp[s]) continue;
        if (s === 0) {
          if (j !== 0) continue;
        } else if (lv[s - 1] === 1 || !f[(s - 1) * K1 + j]) continue;
        if (e === n) {
          if (j !== k - 1) continue;
        } else if (lv[e] === 1 || !g[(e + 1) * K1 + j + 1]) continue;
        diff[s]++;
        diff[e]--;
      }
    }
    const canF = this.canF;
    let run = 0;
    for (let i = 0; i < n; i++) {
      run += diff[i];
      canF[i] = run > 0 ? 1 : 0;
    }
    return true;
  }

  // ---- propagation by line solving: NO_CONFLICT, or -2 - l for a line l with no placement left.
  propagate() {
    for (;;) {
      if (this.lqLen === 0) return NO_CONFLICT;
      const l = this.lineQ[this.lqHead];
      this.lqHead++;
      if (this.lqHead >= this.nl) this.lqHead = 0;
      this.lqLen--;
      const n = this.loadLine(l);
      const clue = this.lineClue[l];
      if (!this.solveLine(n, clue)) {
        this.lineDirty[l] = 0;
        return -2 - l;
      }
      const cells = this.lineCells[l];
      const lv = this.lv;
      const canE = this.canE;
      const canF = this.canF;
      const r = -2 - l;
      for (let i = 0; i < n; i++) {
        if (lv[i] >= 0) continue;
        if (!canE[i]) this.assign(cells[i], 1, r);
        else if (!canF[i]) this.assign(cells[i], 0, r);
      }
      this.lineDirty[l] = 0;
    }
  }

  // Failed-literal probing at level 0: each unknown cell is set both ways and line solved; a side that contradicts
  // fixes the other. Rounds repeat while they fix cells, up to `cap` work. False when the puzzle contradicts.
  probe(cap) {
    const stopAt = this.work + cap;
    let changed = true;
    while (changed && this.work < stopAt) {
      changed = false;
      for (let v = 0; v < this.n && this.work < stopAt; v++) {
        if (this.val[v] >= 0) continue;
        let c1 = false;
        let c0 = false;
        this.trailLim.push(this.trailLen);
        this.assign(v, 1, -1);
        c1 = this.propagate() !== NO_CONFLICT;
        this.backtrack(0);
        this.trailLim.push(this.trailLen);
        this.assign(v, 0, -1);
        c0 = this.propagate() !== NO_CONFLICT;
        this.backtrack(0);
        if (c1 && c0) return false;
        if (c1 || c0) {
          this.assign(v, c1 ? 0 : 1, -1);
          if (this.propagate() !== NO_CONFLICT) return false;
          changed = true;
        }
      }
    }
    return true;
  }

  grid() {
    const g = new Int8Array(this.n);
    for (let v = 0; v < this.n; v++) g[v] = this.val[v] === 1 ? 1 : 0;
    return g;
  }
}

// ---------------------------------------------------------------------------------------------------------------
// A CDCL SAT solver (two watched literals with blockers, VSIDS, phase saving, first-UIP learning with recursive
// minimisation, LBD-based clause deletion, Luby restarts). Literal 2v is v true, 2v+1 is v false.

class Sat {
  constructor(nv) {
    this.nv = nv;
    this.val = new Int8Array(nv).fill(-1);
    this.level = new Int32Array(nv);
    this.reason = new Int32Array(nv).fill(-1);
    this.trail = new Int32Array(nv);
    this.trailLen = 0;
    this.qhead = 0;
    this.trailLim = [];
    this.ar = new Int32Array(1 << 16);
    this.arLen = 0;
    this.arWaste = 0;
    this.clOff = [];
    this.clSize = [];
    this.clLearnt = [];
    this.clLbd = [];
    this.clAct = [];
    this.learnts = [];
    this.wl = new Array(2 * nv).fill(null);
    this.wn = new Int32Array(2 * nv);
    // two-literal clauses of the formula, as (key, other, clause) triples until finalize() packs them by key
    this.binPend = new Int32Array(3 << 16);
    this.binPendLen = 0;
    this.binStart = new Int32Array(2 * nv + 1);
    this.binData = new Int32Array(0);
    this.frozen = false;
    this.activity = new Float64Array(nv);
    this.varInc = 1;
    this.varDecay = 0.85;
    this.claInc = 1;
    this.phase = new Int8Array(nv).fill(0);
    this.heap = new Int32Array(nv);
    this.heapPos = new Int32Array(nv).fill(-1);
    this.heapLen = 0;
    this.seen = new Uint8Array(nv);
    this.levelSeen = new Int32Array(nv + 1);
    this.levelStamp = 0;
    this.work = 0;
    this.conflicts = 0;
    this.unsat = false;
    this.solved = false;
    this.lubyIndex = 0;
    this.restartLimit = 0;
    this.conflictsSinceRestart = 0;
    this.maxLearnts = 4000;
    this.nextReduce = 4000;
    this.started = false;
    this.heapVars = nv;
    this.heapLo = 0;
    this.one = new Int32Array(1);
    this.scan = 0;
  }
  initHeap() {
    for (let v = this.heapLo; v < this.heapVars; v++) if (this.val[v] < 0) this.heapInsert(v);
  }
  heapLess(a, b) {
    const x = this.activity[a];
    const y = this.activity[b];
    return x > y || (x === y && a < b);
  }
  heapUp(i) {
    const h = this.heap;
    const pos = this.heapPos;
    const v = h[i];
    while (i > 0) {
      const pi = (i - 1) >> 1;
      const pv = h[pi];
      if (!this.heapLess(v, pv)) break;
      h[i] = pv;
      pos[pv] = i;
      i = pi;
    }
    h[i] = v;
    pos[v] = i;
  }
  heapDown(i) {
    const h = this.heap;
    const pos = this.heapPos;
    const v = h[i];
    const len = this.heapLen;
    for (;;) {
      let c = 2 * i + 1;
      if (c >= len) break;
      if (c + 1 < len && this.heapLess(h[c + 1], h[c])) c++;
      if (!this.heapLess(h[c], v)) break;
      h[i] = h[c];
      pos[h[i]] = i;
      i = c;
    }
    h[i] = v;
    pos[v] = i;
  }
  heapInsert(v) {
    if (this.heapPos[v] >= 0) return;
    this.heap[this.heapLen] = v;
    this.heapPos[v] = this.heapLen;
    this.heapLen++;
    this.heapUp(this.heapLen - 1);
  }
  heapPop() {
    const h = this.heap;
    const v = h[0];
    this.heapPos[v] = -1;
    this.heapLen--;
    if (this.heapLen > 0) {
      h[0] = h[this.heapLen];
      this.heapPos[h[0]] = 0;
      this.heapDown(0);
    }
    return v;
  }
  bump(v) {
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) {
      for (let i = 0; i < this.nv; i++) this.activity[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    if (this.heapPos[v] >= 0) this.heapUp(this.heapPos[v]);
  }
  litValue(q) {
    const x = this.val[q >> 1];
    return x < 0 ? -1 : x ^ (q & 1);
  }
  enqueue(q, r) {
    const v = q >> 1;
    this.val[v] = (q & 1) ^ 1;
    this.level[v] = this.trailLim.length;
    this.reason[v] = r;
    this.trail[this.trailLen++] = q;
  }
  // Level-0 clause; false when the formula became unsatisfiable.
  addClause(lits) {
    if (this.unsat) return false;
    const out = [];
    for (const q of lits) {
      const x = this.litValue(q);
      if (x === 1) return true;
      if (x === 0) continue;
      if (out.includes(q)) continue;
      if (out.includes(q ^ 1)) return true;
      out.push(q);
    }
    if (out.length === 0) {
      this.unsat = true;
      return false;
    }
    if (out.length === 1) {
      this.enqueue(out[0], -1);
      if (this.propagate() >= 0) {
        this.unsat = true;
        return false;
      }
      return true;
    }
    this.attach(Int32Array.from(out), false);
    return true;
  }
  wpush(lit, a, b) {
    let arr = this.wl[lit];
    if (arr === null) {
      arr = [];
      this.wl[lit] = arr;
    }
    const n = this.wn[lit];
    arr[n] = a;
    arr[n + 1] = b;
    this.wn[lit] = n + 2;
  }
  binPush(key, other, ci) {
    if (this.binPendLen + 3 > this.binPend.length) {
      const na = new Int32Array(this.binPend.length * 2);
      na.set(this.binPend);
      this.binPend = na;
    }
    this.binPend[this.binPendLen++] = key;
    this.binPend[this.binPendLen++] = other;
    this.binPend[this.binPendLen++] = ci;
  }
  // Packs the formula's two-literal clauses by literal and propagates level 0 again over the whole formula. Clauses
  // added later (learnt ones) are all watched. False when the formula is unsatisfiable.
  finalize() {
    const n2 = 2 * this.nv;
    const start = new Int32Array(n2 + 1);
    const pend = this.binPend;
    const len = this.binPendLen;
    for (let t = 0; t < len; t += 3) start[pend[t] + 1] += 2;
    for (let i = 0; i < n2; i++) start[i + 1] += start[i];
    const data = new Int32Array(start[n2]);
    const fill = start.slice(0, n2);
    for (let t = 0; t < len; t += 3) {
      const k = pend[t];
      data[fill[k]++] = pend[t + 1];
      data[fill[k]++] = pend[t + 2];
    }
    this.binStart = start;
    this.binData = data;
    this.binPend = null;
    this.frozen = true;
    if (this.unsat) return false;
    this.qhead = 0;
    if (this.propagate() >= 0) this.unsat = true;
    return !this.unsat;
  }
  attach(lits, learnt) {
    const ci = this.clOff.length;
    const L = lits.length;
    if (this.arLen + L > this.ar.length) {
      const na = new Int32Array(Math.max(this.ar.length * 2, this.arLen + L));
      na.set(this.ar.subarray(0, this.arLen));
      this.ar = na;
    }
    for (let t = 0; t < L; t++) this.ar[this.arLen + t] = lits[t];
    this.clOff.push(this.arLen);
    this.clSize.push(L);
    this.arLen += L;
    this.clLearnt.push(learnt);
    this.clLbd.push(0);
    this.clAct.push(0);
    if (L === 2 && !this.frozen) {
      this.binPush(lits[0] ^ 1, lits[1], ci);
      this.binPush(lits[1] ^ 1, lits[0], ci);
    } else {
      this.wpush(lits[0] ^ 1, ci, lits[1]);
      this.wpush(lits[1] ^ 1, ci, lits[0]);
    }
    return ci;
  }
  // Unit propagation: -1, or the conflicting clause. A literal implied by a two-literal clause keeps the other
  // literal as its reason (reason -2 - lit); one implied by a longer clause keeps the clause.
  propagate() {
    const val = this.val;
    const ar = this.ar;
    const clOff = this.clOff;
    const clSize = this.clSize;
    while (this.qhead < this.trailLen) {
      const p = this.trail[this.qhead++];
      const fl = p ^ 1; // now false
      const bd = this.binData;
      const b0 = this.binStart[p];
      const b1 = this.binStart[p + 1];
      this.work += (b1 - b0) >> 1;
      for (let i = b0; i < b1; i += 2) {
        const q = bd[i];
        const qv = val[q >> 1];
        if (qv < 0) this.enqueue(q, -3 - fl);
        else if ((qv ^ (q & 1)) === 0) return bd[i + 1];
      }
      const len = this.wn[p];
      if (len === 0) continue;
      const ws = this.wl[p];
      let i = 0;
      let j = 0;
      this.work += len;
      while (i < len) {
        const ci = ws[i];
        const blocker = ws[i + 1];
        i += 2;
        const bv = val[blocker >> 1];
        if (bv >= 0 && (bv ^ (blocker & 1)) === 1) {
          ws[j++] = ci;
          ws[j++] = blocker;
          continue;
        }
        const L = clSize[ci];
        if (L === 0) continue;
        const off = clOff[ci];
        let first = ar[off];
        if (first === fl) {
          first = ar[off + 1];
          ar[off] = first;
          ar[off + 1] = fl;
        }
        const fv = val[first >> 1];
        if (first !== blocker && fv >= 0 && (fv ^ (first & 1)) === 1) {
          ws[j++] = ci;
          ws[j++] = first;
          continue;
        }
        let found = false;
        for (let k = off + 2; k < off + L; k++) {
          const q = ar[k];
          const qv = val[q >> 1];
          if (qv < 0 || (qv ^ (q & 1)) === 1) {
            ar[off + 1] = q;
            ar[k] = fl;
            this.wpush(q ^ 1, ci, first);
            found = true;
            break;
          }
        }
        if (found) continue;
        ws[j++] = ci;
        ws[j++] = first;
        if (fv >= 0) {
          while (i < len) ws[j++] = ws[i++];
          this.wn[p] = j;
          return ci;
        }
        this.enqueue(first, ci);
      }
      this.wn[p] = j;
    }
    return -1;
  }
  backtrack(lvl) {
    if (this.trailLim.length <= lvl) return;
    const stop = this.trailLim[lvl];
    for (let t = this.trailLen - 1; t >= stop; t--) {
      const v = this.trail[t] >> 1;
      this.phase[v] = this.val[v];
      this.val[v] = -1;
      if (v < this.heapVars && v >= this.heapLo) this.heapInsert(v);
      else if (v < this.scan) this.scan = v;
    }
    this.trailLen = stop;
    this.qhead = stop;
    this.trailLim.length = lvl;
  }
  bumpClause(ci) {
    this.clAct[ci] += this.claInc;
    if (this.clAct[ci] > 1e20) {
      for (const x of this.learnts) this.clAct[x] *= 1e-20;
      this.claInc *= 1e-20;
    }
  }
  analyze(conf) {
    const seen = this.seen;
    const learnt = [0];
    const cur = this.trailLim.length;
    let pathC = 0;
    let idx = this.trailLen - 1;
    let p = -1;
    let ci = conf;
    const one = this.one;
    let arr = this.ar;
    let off = this.clOff[conf];
    let len = this.clSize[conf];
    let start = 0;
    for (;;) {
      if (ci >= 0 && this.clLearnt[ci]) this.bumpClause(ci);
      this.work += len;
      for (let t = start; t < len; t++) {
        const q = arr[off + t];
        const v = q >> 1;
        if (seen[v] || this.level[v] === 0) continue;
        seen[v] = 1;
        this.bump(v);
        if (this.level[v] >= cur) pathC++;
        else learnt.push(q);
      }
      while (!seen[this.trail[idx] >> 1]) idx--;
      p = this.trail[idx];
      idx--;
      const v = p >> 1;
      seen[v] = 0;
      pathC--;
      if (pathC === 0) break;
      ci = this.reason[v];
      if (ci >= 0) {
        arr = this.ar;
        off = this.clOff[ci];
        len = this.clSize[ci];
        start = 1;
      } else {
        one[0] = -3 - ci;
        arr = one;
        off = 0;
        len = 1;
        start = 0;
      }
    }
    learnt[0] = p ^ 1;
    const toClear = learnt.slice(1);
    let abstract = 0;
    for (let t = 1; t < learnt.length; t++) abstract |= 1 << (this.level[learnt[t] >> 1] & 31);
    let jj = 1;
    for (let t = 1; t < learnt.length; t++) {
      const q = learnt[t];
      const v = q >> 1;
      if (this.reason[v] === -1 || !this.litRedundant(v, abstract, toClear)) learnt[jj++] = q;
    }
    learnt.length = jj;
    for (let t = 0; t < toClear.length; t++) seen[toClear[t] >> 1] = 0;
    let bt = 0;
    if (learnt.length > 1) {
      let mi = 1;
      for (let t = 2; t < learnt.length; t++) if (this.level[learnt[t] >> 1] > this.level[learnt[mi] >> 1]) mi = t;
      const tmp = learnt[1];
      learnt[1] = learnt[mi];
      learnt[mi] = tmp;
      bt = this.level[learnt[1] >> 1];
    }
    return { learnt, bt };
  }
  litRedundant(v0, abstract, toClear) {
    const seen = this.seen;
    const stack = [v0];
    const top = toClear.length;
    while (stack.length > 0) {
      const v = stack.pop();
      const r = this.reason[v];
      let arr = this.ar;
      let off = 0;
      let len = 1;
      let start = 0;
      if (r >= 0) {
        off = this.clOff[r];
        len = this.clSize[r];
        start = 1;
      } else {
        arr = this.one;
        arr[0] = -3 - r;
      }
      this.work += len;
      for (let t = start; t < len; t++) {
        const q = arr[off + t];
        const u = q >> 1;
        if (seen[u] || this.level[u] === 0) continue;
        if (this.reason[u] !== -1 && ((1 << (this.level[u] & 31)) & abstract) !== 0) {
          seen[u] = 1;
          stack.push(u);
          toClear.push(q);
        } else {
          for (let s = top; s < toClear.length; s++) seen[toClear[s] >> 1] = 0;
          toClear.length = top;
          return false;
        }
      }
    }
    return true;
  }
  computeLbd(lits) {
    this.levelStamp++;
    let lbd = 0;
    for (let t = 0; t < lits.length; t++) {
      const lv = this.level[lits[t] >> 1];
      if (this.levelSeen[lv] !== this.levelStamp) {
        this.levelSeen[lv] = this.levelStamp;
        lbd++;
      }
    }
    return lbd;
  }
  reduceDb() {
    const keep = [];
    const cand = [];
    for (const ci of this.learnts) {
      const v = this.ar[this.clOff[ci]] >> 1;
      const locked = this.reason[v] === ci && this.val[v] >= 0;
      if (locked || this.clLbd[ci] <= 2) keep.push(ci);
      else cand.push(ci);
    }
    const lbd = this.clLbd;
    const act = this.clAct;
    cand.sort((a, b) => lbd[a] - lbd[b] || act[b] - act[a] || a - b);
    const half = cand.length >> 1;
    for (let t = 0; t < cand.length; t++) {
      if (t < half) keep.push(cand[t]);
      else {
        this.arWaste += this.clSize[cand[t]];
        this.clSize[cand[t]] = 0;
      }
    }
    keep.sort((a, b) => a - b);
    this.learnts = keep;
    if (this.arWaste * 2 > this.arLen) {
      const na = new Int32Array(this.ar.length);
      let n = 0;
      for (let ci = 0; ci < this.clOff.length; ci++) {
        const L = this.clSize[ci];
        if (L === 0) continue;
        na.set(this.ar.subarray(this.clOff[ci], this.clOff[ci] + L), n);
        this.clOff[ci] = n;
        n += L;
      }
      this.ar = na;
      this.arLen = n;
      this.arWaste = 0;
    }
  }
  luby(i) {
    let size = 1;
    let seq = 0;
    while (size < i + 1) {
      seq++;
      size = 2 * size + 1;
    }
    let x = i;
    while (size - 1 !== x) {
      size = (size - 1) >> 1;
      seq--;
      x = x % size;
    }
    return 1 << seq;
  }
  run(budget) {
    if (this.solved || this.unsat) return this.solved;
    const stopAt = this.work + budget;
    if (!this.started) {
      this.started = true;
      this.initHeap();
      this.restartLimit = 30 * this.luby(this.lubyIndex++);
    }
    while (this.work < stopAt) {
      const conf = this.propagate();
      if (conf >= 0) {
        this.conflicts++;
        this.conflictsSinceRestart++;
        if (this.trailLim.length === 0) {
          this.unsat = true;
          return false;
        }
        const { learnt, bt } = this.analyze(conf);
        this.backtrack(bt);
        if (learnt.length === 1) this.enqueue(learnt[0], -1);
        else {
          const ci = this.attach(Int32Array.from(learnt), true);
          this.clLbd[ci] = this.computeLbd(learnt);
          this.learnts.push(ci);
          this.bumpClause(ci);
          this.enqueue(learnt[0], ci);
        }
        this.varInc /= this.varDecay;
        this.claInc /= 0.999;
        if (this.conflicts >= this.nextReduce) {
          this.nextReduce = this.conflicts + this.maxLearnts;
          this.maxLearnts += 300;
          this.reduceDb();
        }
        continue;
      }
      if (this.conflictsSinceRestart >= this.restartLimit) {
        this.conflictsSinceRestart = 0;
        this.restartLimit = 30 * this.luby(this.lubyIndex++);
        this.backtrack(0);
        continue;
      }
      let v = -1;
      while (this.heapLen > 0) {
        const u = this.heapPop();
        if (this.val[u] < 0) {
          v = u;
          break;
        }
      }
      if (v < 0) {
        if (this.heapLo === 0 && this.scan < this.heapVars) this.scan = this.heapVars;
        while (this.scan < this.nv && this.val[this.scan] >= 0) this.scan++;
        if (this.scan < this.nv) v = this.scan;
      }
      if (v < 0) {
        this.solved = true;
        return true;
      }
      this.trailLim.push(this.trailLen);
      this.enqueue(2 * v + (this.phase[v] ? 0 : 1), -1);
    }
    return false;
  }
}

// The order encoding of a puzzle: cell v is variable v (true: filled); for line block j, B(j,p) = "block j starts at
// or before p". Cells already known (fixed, -1 unknown) are added as units.
function encode(p, fixed) {
  const W = p.w;
  const H = p.h;
  let nv = W * H;
  const lines = [];
  for (let y = 0; y < H; y++) {
    const cells = [];
    for (let x = 0; x < W; x++) cells.push(y * W + x);
    lines.push({ cells, clue: p.rows[y] });
  }
  for (let x = 0; x < W; x++) {
    const cells = [];
    for (let y = 0; y < H; y++) cells.push(y * W + x);
    lines.push({ cells, clue: p.cols[x] });
  }
  // block j of a line starts within [e[j], lt[j]]; B(j,q) for q in [e[j], lt[j]) is variable base[j] + q - e[j]
  for (const ln of lines) {
    const n = ln.cells.length;
    const clue = ln.clue;
    const k = clue.length;
    ln.e = new Array(k);
    ln.lt = new Array(k);
    ln.base = new Array(k);
    let acc = 0;
    for (let j = 0; j < k; j++) {
      ln.e[j] = acc;
      acc += clue[j] + 1;
    }
    acc = 0;
    for (let j = k - 1; j >= 0; j--) {
      acc += clue[j];
      ln.lt[j] = n - acc;
      acc += 1;
    }
    for (let j = 0; j < k; j++) {
      ln.base[j] = nv;
      nv += Math.max(0, ln.lt[j] - ln.e[j]);
    }
  }
  const sat = new Sat(nv);
  for (let v = 0; v < W * H; v++) if (fixed[v] >= 0) sat.addClause([2 * v + (fixed[v] ? 0 : 1)]);
  const TRUE = -2;
  const FALSE = -3;
  let ok = true;
  const out = [];
  for (const ln of lines) {
    if (!ok) break;
    const n = ln.cells.length;
    const clue = ln.clue;
    const k = clue.length;
    const { e, lt, base } = ln;
    const B = (j, q) => {
      if (j >= k) return FALSE;
      if (q < e[j]) return FALSE;
      if (q >= lt[j]) return TRUE;
      return 2 * (base[j] + q - e[j]);
    };
    const X = (i) => 2 * ln.cells[i];
    const neg = (q) => (q === TRUE ? FALSE : q === FALSE ? TRUE : q ^ 1);
    const add = (a, b, c, d) => {
      if (!ok || a === TRUE || b === TRUE || c === TRUE || d === TRUE) return;
      out.length = 0;
      if (a >= 0) out.push(a);
      if (b >= 0) out.push(b);
      if (c >= 0) out.push(c);
      if (d >= 0) out.push(d);
      ok = sat.addClause(out);
    };
    if (k === 0) {
      for (let i = 0; i < n; i++) add(X(i) ^ 1, FALSE, FALSE, FALSE);
      continue;
    }
    for (let j = 0; j < k; j++) {
      // B(j,q) implies B(j,q+1); block j+1 starting by q needs block j started by q - clue[j] - 1; a block that
      // started by i and not by i - clue[j] covers cell i
      for (let q = e[j]; q < lt[j] - 1; q++) add(neg(B(j, q)), B(j, q + 1), FALSE, FALSE);
      if (j + 1 < k) for (let q = e[j + 1]; q < lt[j + 1]; q++) add(neg(B(j + 1, q)), B(j, q - clue[j] - 1), FALSE, FALSE);
      for (let i = e[j]; i < lt[j] + clue[j]; i++) add(neg(B(j, i)), B(j, i - clue[j]), X(i), FALSE);
    }
    for (let i = 0; i < n; i++) {
      // the blocks that surely ended before i: a filled cell needs a later block started by i, and the last block
      // started by i must cover it
      let jm = -1;
      while (jm + 1 < k && i >= lt[jm + 1] + clue[jm + 1]) jm++;
      add(X(i) ^ 1, B(jm + 1, i), FALSE, FALSE);
      for (let j = jm + 1; j < k; j++) {
        if (i < e[j]) break;
        add(X(i) ^ 1, neg(B(j, i)), B(j + 1, i), neg(B(j, i - clue[j])));
      }
    }
  }
  sat.finalize();
  return sat;
}

// ---------------------------------------------------------------------------------------------------------------
// The set: every puzzle is line solved, then encoded for the SAT solver; every open puzzle gets a slice of work in
// turn, slices doubling each round, until all are solved or the fixed total is spent. Solved puzzles are written at
// once; the rest are written (as they stand) at the end.

const TOTAL_WORK = 1.7e9;
const FIRST_SLICE = 2.0e6;
const PROBE_CAP = 800e6;
const DP_COST = 0.3;

const ids = readdirSync(IN)
  .filter((d) => /^[A-Za-z0-9._-]+$/.test(d))
  .sort();
const jobs = [];
for (const id of ids) {
  let p;
  try {
    p = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
  } catch {
    continue;
  }
  jobs.push({ id, p, stage: 0, fixed: null, sat: null, done: false, dead: false, work: 0, conflicts: 0, unk: 0 });
}

function write(job, grid) {
  mkdirSync(join(OUT, job.id), { recursive: true });
  writeFileSync(join(OUT, job.id, 'solution.txt'), gridText(job.p, grid));
}
// The puzzle's grid as it stands (unknown cells empty).
function bestGrid(job) {
  const n = job.p.w * job.p.h;
  const g = new Int8Array(n);
  for (let v = 0; v < n; v++) {
    const x = job.sat ? job.sat.val[v] : job.fixed ? job.fixed[v] : 0;
    g[v] = x === 1 ? 1 : 0;
  }
  return g;
}
// One slice of a puzzle's work: line solving, probing and encoding the first time, the SAT search after. True when
// the puzzle's grid is complete.
function step(job, budget) {
  if (job.stage === 0) {
    job.stage = 1;
    const ls = new Solver(job.p);
    const ok = ls.propagate() === NO_CONFLICT && (ls.trailLen === ls.n || ls.probe(PROBE_CAP));
    job.work += ls.work * DP_COST;
    job.fixed = ls.val;
    job.unk = ls.n - ls.trailLen;
    if (!ok) {
      job.dead = true;
      return false;
    }
    if (ls.trailLen === ls.n) return true;
    const sat = encode(job.p, ls.val);
    sat.heapLo = job.p.w * job.p.h; // decisions on the blocks' starts; the cells follow
    if (sat.unsat) {
      job.dead = true;
      return false;
    }
    job.sat = sat;
    return false;
  }
  const sat = job.sat;
  const before = sat.work;
  const ok = sat.run(budget);
  job.work += sat.work - before;
  job.conflicts = sat.conflicts;
  if (sat.unsat) job.dead = true;
  return ok;
}

let spent = 0;
let slice = FIRST_SLICE;
for (;;) {
  let open = 0;
  for (const job of jobs) {
    if (job.done || job.dead) continue;
    if (spent >= TOTAL_WORK) break;
    const before = job.work;
    const ok = step(job, Math.min(slice, TOTAL_WORK - spent));
    spent += job.work - before;
    if (ok) {
      const g = bestGrid(job);
      if (verify(job.p, g)) {
        job.done = true;
        write(job, g);
        job.sat = null;
        job.fixed = null;
      } else job.dead = true;
    } else if (!job.dead) open++;
  }
  if (open === 0 || spent >= TOTAL_WORK) break;
  slice *= 2;
}
for (const job of jobs) if (!job.done) write(job, bestGrid(job));
