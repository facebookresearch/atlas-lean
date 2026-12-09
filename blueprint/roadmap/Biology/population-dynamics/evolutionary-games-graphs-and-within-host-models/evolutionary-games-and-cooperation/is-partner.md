# Partner strategy in the iterated prisoner's dilemma

For stage payoffs `R, S, T, P` and a
real `δ`, a strategy `σ` of player I is a partner strategy when it is nice and, for
every strategy `τ` of player II, `π_I < R` implies `π_II < R`. Here `π_I = v · g_I` and
`π_II = v · g_II`, with `v = discountedDist σ τ δ`, `g_I = (R, S, T, P)` (`payoffX`) and
`g_II = (R, T, S, P)` (`payoffY`).

## Sources

- C. Hilbe, A. Traulsen and K. Sigmund, Games and Economic Behavior 92 (2015), 41–52, Definition 3 (i).
