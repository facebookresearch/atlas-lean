# Value function of the presymptomatic-spread epidemic game

For agent parameters `m`, an
infectious-activity process `β`, a constant activity reward `α`, a state `x` and a time `t`,
`valueFunction m β α x t` is the infimum of the costs (`cost`) of the state–activity laws from the
unit weight on `x` under the shifted process `r ↦ β (t + r)` and the reward `α`: both the running
cost and the terminal cost are discounted from time `t`. The infimum of a set of reals that is
empty or unbounded below is `0`.

## Sources

- Olmez et al., arXiv:2206.02222v1, Section III.A, equation (2) (the value function `v_t(x)`). The source's (2) minimises over its admissible controls, adapted to the state, with the terminal term `e^{-γT} φ(X_T)`; here the infimum runs over all state–activity laws, and the terminal cost is discounted from `t`, as the source's `v_t(r) = φ̄(r)`, `v_t(d) = φ̄(d)` and Table I read.
