# Natural parameters of a sample

For `n` samples with design matrix `X ∈ ℝ^(n×d)` (rows
`x_i`) and confounder matrix `Z ∈ ℝ^(n×r)` (rows `z_i`), `Θ = X Bᵀ + Z Γᵀ ∈ ℝ^(n×p)`; its row `i` is
`B x_i + Γ z_i` (`naturalParamMatrix_apply`).

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.2.
