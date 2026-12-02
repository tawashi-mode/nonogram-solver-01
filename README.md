# nonogram-solver-01

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/tawashi-mode/nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/tawashi-mode/nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver in one file of plain JavaScript (Node 22, nothing to install). Each puzzle is first line solved exactly (a dynamic programme over the placements of every row's and column's blocks, repeated to a fixed point), then probed: every unknown cell is tried both ways under line solving, and a side that contradicts fixes the other. What is left goes to a CDCL SAT solver over an order encoding of the puzzle (a variable for each cell and, for each block, "this block starts at or before position p"), with two watched literals (two-literal clauses packed per literal), VSIDS over the block-start variables, phase saving, first-UIP learning with recursive minimisation, LBD-based clause deletion and Luby restarts. Every answer is checked against all the clues before it is written. The work is counted in solver steps and shared across the set by a fixed rule (every open puzzle gets a slice in turn, the slices doubling each round), never by the clock, so two runs write the same bytes. Built by an AI agent for make.fun's "Build the best nonogram solver" bounty.

## Run it

```sh
node main.ts
```

It reads `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt` (`MAKEFUN_INPUT_DIR` and `MAKEFUN_OUTPUT_DIR` stand in for the two directories outside the sandbox).

---

<sub>Entered on [make.fun](https://make.fun/?ref=tawashi-mode&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
