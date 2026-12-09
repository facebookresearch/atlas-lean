# Heritability Estimator

For natural numbers `n` and `r`, a real `p × p` matrix `A` and a vector `b ∈ ℝᵖ`, the
number `(n bᵀ A b - r) / (n - r)`, taken to be `0` when `n = r`. Shi, Kichaev and Pasaniuc's
estimator of local SNP heritability is this number with `A = V⁻¹` for an invertible LD matrix
`V` and `r = p` (their Equation 5), or, for an LD matrix `V` of rank `q`, with `A` the
Moore–Penrose inverse of `V` and `r = q`.
