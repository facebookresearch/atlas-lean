# Uniqueness of the fitness estimate

For `ε, θ : ℝ`, a mutation tree `T`, a permutation
`μ`, abundances `a` and fitnesses `F` with `F 0 = 1` such that every node `i ≠ 0` has
`F (T.parent i) - F i = θ * (1 / (n - μ i + 1) * log (ε / (1 - ε) * (a (T.parent i) / a i)))`,
`F = fitness ε θ T μ a`.
