# Effect Estimate

The formula for the effect sizes given a latent matrix `W`: the `p × d` matrix `B̂` with
`B̂ᵀ = (XᵀX + λ I)⁻¹ Xᵀ (Y - W)`, where `λ = lam` and the inverse is Mathlib's (`0` for a singular
matrix), so that it is defined for every `lam`. For `lam > 0` it is the ridge regression of
`Y - W` on `X`. When moreover `d < n` and `Q`, `σ` come from a singular value decomposition
`X = Q Σ Rᵀ`, then with `W = latentEstimate Y lam Q σ K` it completes the ridge estimates
(`ridge_estimates`).
