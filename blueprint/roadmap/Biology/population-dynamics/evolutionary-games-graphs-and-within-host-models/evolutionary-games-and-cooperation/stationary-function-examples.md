# Zeros of `F` depend on the delays and on column shifts

For the payoffs `a = 3e`, `b = e`,
`c = 1`, `d = 3` (`e = exp 1`), the frequency `1/2` is a zero of the stationary-state function `F`
(`stationaryFunction`) for the delays `(τ_C, τ_D) = (1, 0)` but not for `(2, 0)`, and it is no
longer a zero for `(1, 0)` once `2` is added to the first column of the payoff matrix
(`a = 3e + 2`, `c = 3`). In contrast, adding a constant `k` to the first column of any payoff
matrix changes no interior rest point of the replicator dynamics without delays.

## Sources

- J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Appendix, Section 1 (stationary states depend on the delays, and adding a constant to a column of the payoff matrix changes them, unlike for `τ_C = τ_D`); the example is derived here.
