# Posterior Score

For a state `s = (n, (π, σ², c))`, the score is `0` unless `s` is `Valid L U`, and otherwise the
product of the Poisson(`r`) mass of `n + 1`; the Dirichlet(`γ, …, γ`) density of
`(π 0, …, π (n - 1))` (unnormalized density divided by the multivariate Beta function); for each
`j`, the inverse-gamma(`α`, `β`) density at `σ² j`, `gammaPDF α β (σ² j)⁻¹ * ((σ² j)⁻¹) ^ 2`,
divided by the inverse-gamma mass of `[L, U]`; the center prior mass of `c`; and the likelihood
of `(π, σ², c)`.
