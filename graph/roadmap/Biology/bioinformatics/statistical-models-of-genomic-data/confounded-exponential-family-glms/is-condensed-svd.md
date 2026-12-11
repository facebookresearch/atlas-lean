# Condensed singular value decomposition

`E = √(n p) U diag(σ) Vᵀ` with `Uᵀ U = I_r`,
`Vᵀ V = I_r` and `σ ≥ 0`: the decomposition `E / √(n p) = U Σ Vᵀ` of the latent component in step 2
of GCATE. The singular values need not be ordered.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 3, Algorithm 1, step 2.
