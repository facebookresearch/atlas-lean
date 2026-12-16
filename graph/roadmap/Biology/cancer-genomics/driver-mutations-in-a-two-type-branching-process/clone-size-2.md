# Size of a clone of the first growing type

`cloneSize b d ω s` is the number of cells at
age `s ≥ 0` of a clone founded by one cell, in the linear birth–death process with division rate
`b` and death rate `d` per cell, built from the steps `ω` (of law `cloneInputMeasure b d`) by the
jump-chain/holding-time construction. When `b + d > 0`, from `m ≥ 1` cells the clone waits an
exponential time of rate `(b + d) m` and then gains a cell with probability `b / (b + d)` or
loses one otherwise, and `0` is absorbing. When `b = d = 0`, every state has total rate `0`, so
the construction uses the holding rate `1` and the point mass at the current state as jump law
(`EventJumpHold.holdRate`, `EventJumpHold.jumpPMF`): the clone keeps its one cell, almost surely.
It is the type-`(k + 1)` population of the process started from one type-`(k + 1)` cell (the
source's `N''_{k+1}`, Appendix A) when type-`(k + 1)` cells do not mutate further.

## Sources

- R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, model (1), Appendix A (the process `N''` started from one type-`(k + 1)` cell), Appendix A.1 and A.1.1.
