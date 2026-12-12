# Regression on the covariates alone gives the confounded coefficient

If the entries of
`x xᵀ` and of `z xᵀ` are integrable and `E[x xᵀ]` is invertible, the population regression
coefficient of `θ = B x + Γ z` on `x` is `E[θ xᵀ] E[x xᵀ]⁻¹ = B + Γ D` with
`D = E[z xᵀ] E[x xᵀ]⁻¹`: the confounded coefficient, which differs from the direct effect `B`
unless `Γ D = 0`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.1.
