# Fitness estimate (Eq. (8))

For `ε, θ : ℝ`, a mutation tree `T`, a permutation `μ` of
the nodes, abundances `a` and a node `i`, the value
`1 - θ * ∑ j ∈ A_i \ {0}, 1 / (n - μ j + 1) * log (ε / (1 - ε) * (a (T.parent j) / a j))`,
where `A_i = ancestors T i`.

## Sources

- Skums, Tsyvina and Zelikovsky, Bioinformatics 35 (2019) i398–i407, Eq. (8).
