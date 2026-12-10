# Sub-Gaussian latent factors and well-spread loadings (Assumption 3)

The latent factors
`w_i` are `ν`-sub-Gaussian (`IsSubGaussianVector`) with zero mean and covariance `Σ_w`
satisfying `C⁻¹ ≤ λ_r(Σ_w) ≤ λ_1(Σ_w) ≤ C`, and the loadings satisfy `C⁻¹ ≤ λ_r(p⁻¹ Γ Γᵀ) ≤ C` and
`‖γ_j‖₂ ≤ C` for every row `γ_j` of `Γ`. Here `λ_k` is the `k`-th largest eigenvalue
(`Matrix.sortedEigenvalue`).

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 3, Assumption 3.
