# Latent Estimate

The formula `Ŵ = Q D_λ⁻¹ svd_K(D_λ Qᵀ Y)` for the latent matrix of the ridge estimates, for
an `n × p` response matrix `Y`, a real `lam`, an `n × n` matrix `Q`, `σ : Fin d → ℝ` and a rank
`K`, where `D_λ = shrinkage n lam σ`, `svd_K` is the rank-`K` truncated singular value
decomposition `truncSVD`, and `D_λ⁻¹` is Mathlib's inverse (`0` for a singular matrix). It is
defined for all arguments. When `lam > 0`, `d < n` and `Q`, `σ` come from a singular value
decomposition `X = Q Σ Rᵀ`, it is, with `effectEstimate`, a minimizer of `ridgeLoss` over latent
matrices of rank at most `K` (`ridge_estimates`).
