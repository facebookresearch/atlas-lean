# Covariance of the confounding component

If the entries of `w wᵀ` are integrable, then
`E[(Γ w) (Γ w)ᵀ] = Γ E[w wᵀ] Γᵀ`. For a mean-zero `w` with covariance `Σ_w` this is
`Cov(Γ w) = Γ Σ_w Γᵀ`, the residual covariance of `θ` after its regression on `x`; when its `r`-th
largest eigenvalue is positive it determines the projection `P_Γ`
(`hatMatrix_eq_of_mul_mul_transpose_eq`).

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.1.
