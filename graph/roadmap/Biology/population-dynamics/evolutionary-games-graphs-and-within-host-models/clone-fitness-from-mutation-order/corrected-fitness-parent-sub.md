# Corrected Fitness parent sub

For `ε, θ : ℝ`, a mutation tree `T`, a permutation `μ`, abundances `a` and a node `i ≠ 0`,
`correctedFitness T ε θ μ a (T.parent i) - correctedFitness T ε θ μ a i` equals
`θ * (1 / (n - μ i + 1) * log (ε / (1 - ε) * K * (a (T.parent i) / a i)))` with
`K = (1 - ε) ^ laterBirths T μ i i / (1 - ε) ^ laterBirths T μ i (T.parent i)`.
