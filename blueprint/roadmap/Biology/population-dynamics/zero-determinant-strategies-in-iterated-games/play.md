# Play of two strategies in the iterated prisoner's dilemma

For a strategy `σ` of player I
and a strategy `τ` of player II, `play σ τ t` is the outcome of round `t`, read from player I's
side (`0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`, player I's action first), defined by recursion on
`t`: with `h` the outcomes `play σ τ 0, …, play σ τ (t - 1)` of the earlier rounds, player I
cooperates in round `t` exactly when `σ.coop t h = 1`, and player II exactly when
`τ.coop t h' = 1`, where `h'` is `h` with `CD` and `DC` exchanged.

## Sources

- J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 3.1 (the history of the actions of the earlier rounds) and Section 3.3 (the actions that the unfolding of two strategies implies in each round); the recursion through cooperation probabilities is derived here.
