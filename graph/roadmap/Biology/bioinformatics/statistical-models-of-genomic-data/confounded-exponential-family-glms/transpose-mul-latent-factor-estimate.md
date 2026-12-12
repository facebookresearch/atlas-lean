# Normalization of the latent factors

If `Uᵀ U = I_r` and `σ ≥ 0`, then
`Ŵᵀ Ŵ = n diag(σ)`, so `Ŵᵀ Ŵ / n` is diagonal, as the constraint of problem (3.6) requires.
Together with `transpose_mul_latentCoefEstimate`, when also `Vᵀ V = I_r` and `n, p > 0`,
`Ŵᵀ Ŵ / n = Γ̂ᵀ Γ̂ / p = diag(σ)`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 3.2, problem (3.6).
