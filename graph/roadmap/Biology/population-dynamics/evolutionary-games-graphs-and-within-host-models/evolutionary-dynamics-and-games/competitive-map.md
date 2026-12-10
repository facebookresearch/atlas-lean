# The purely competitive map

For a real `3 × 3` payoff matrix `U` with normalized matrix
`Ũ` (`normalizedPayoff`), the map sends `p ∈ ℝ³` to the vector with coordinates
`2 p_i (Ũ p)_i = 2 p_i ∑_j ũ_ij p_j`. It is defined on the Euclidean space `ℝ³`, whose distance
is the Euclidean one.

Veller and Rajpaul's update of the population state `p_t` of an infinite population without
mutations is `p_{i,t+1} = p_{i,t}² + 2 ∑_{j ≠ i} p_{i,t} p_{j,t} ũ_ij`, their equation (1).

## Sources

- C. Veller and V. Rajpaul, *Phys. Rev. E* 86(4) (2012) 041907, numbering of arXiv:1208.2583v2 (the version read): Section III.A, equation (1).
