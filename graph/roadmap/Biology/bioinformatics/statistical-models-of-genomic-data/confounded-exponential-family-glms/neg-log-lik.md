# Negative log-likelihood

For a regular exponential family with log-partition function `A`,
responses `Y ∈ ℝ^(n×p)` and natural parameters `Θ ∈ ℝ^(n×p)`,
`L(Θ) = -(1/n) ∑_(i,j) (y_ij θ_ij - A(θ_ij))`, the negative log-likelihood without the terms
`log h(y_ij)`. With no samples (`n = 0`) the sum is empty and `L = 0`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.2, equation (2.3).
