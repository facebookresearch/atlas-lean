# Step 2 of GCATE: latent coefficients

`Γ̂ = √p V Σ^(1/2)` for a condensed singular value
decomposition `Ŵ₀ Γ̂₀ᵀ = √(n p) U Σ Vᵀ` (`IsCondensedSVD`), with `Σ = diag(σ)`. Its column space
estimates that of the true loadings.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 3, Algorithm 1, step 2.
