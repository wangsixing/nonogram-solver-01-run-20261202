# nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/wangsixing/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/wangsixing/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver that answers a whole 10-puzzle set in one run. Exact DP line
solving with forward/backward placement tables, propagation over a work queue,
single-cell probing (failed-literal detection) to a fixpoint, recursive
most-constrained-line assignment with placement unranking, and a
verify-against-every-clue step before any solution is believed. Deterministic:
all search is bounded by node/probe counts, never by the wall clock.

Practice set: 600,000 / 1,000,000 — solves the six puzzles up to 49×40
(including the 44×43) and answers every instance in the stated format, in
about 16 seconds of the 60-second wall budget.

## Run it

```sh
node main.ts
```

Reads `/input/<id>/puzzle.txt` for each instance and writes
`/output/<id>/solution.txt` (`#` filled, `.` empty, one line a row).
`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the directories for
local runs.

---

<sub>Entered on [make.fun](https://make.fun/?ref=t8dtawc3&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
