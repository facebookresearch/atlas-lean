# Probability solutions of the stationary master equation of a May–Leonard network

For rate
constants `κ`, the functions `π : ℕ³ → ℝ` that are nonnegative, sum to `1` (`HasSum π 1`) and
solve the stationary chemical master equation of `network` with the mass-action propensities
`λ_r(x) = κ_r ∏_s x_s (x_s - 1) ⋯ (x_s - src_s + 1)`
(`StochasticCRNErgodicity.IsStationaryMasterSolution`): at every state `x`,
`π(x) ∑_r λ_r(x) = ∑_r π(w_r) λ_r(w_r)`, the second sum over the reactions `r` whose product
complex fits into `x`, with `w_r = x - prod r + src r` the state that `r` moves to `x`. The
equation is defined for all real `κ`; it is the master equation of the network's stochastic
mass-action chain when `κ ≥ 0`.

## Sources

- N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Appendix B, Eq. (B1), where a stationary distribution solves `dp/dt = 0`.
