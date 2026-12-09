# Unique stationary distribution of a stochastic matrix with a state reachable from all

Let `P` be row-stochastic and `r` a state reached from every state with positive probability: for
every state `i` there is `n` with `0 < (P ^ n) i r`. Then `P` has exactly one stationary
distribution: one `π` with `π ≥ 0`, `∑ i, π i = 1` and `π ᵥ* P = π`.

## Sources

- existence is `MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary`; uniqueness is `eq_of_vecMul_eq_self_of_reachable`. Compare Levin, Peres and Wilmer, Corollary 1.17, for irreducible chains, and `MathlibExt.Probability.FiniteMarkovChainConvergence.stationary_unique`, for primitive ones.
