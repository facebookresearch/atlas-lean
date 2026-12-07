# Projection coefficient of the confounders on the covariates

`D = S_zx S_xx⁻¹ ∈ ℝ^(r×d)` for
the second-moment matrices `S_zx = E[z xᵀ]` and `S_xx = E[x xᵀ]`. When the entries of `x xᵀ` and
`z xᵀ` are integrable and `S_xx` is invertible, `D x` satisfies the normal equations
`E[(z - D x) xᵀ] = 0` (`secondMoment_latentResidual`). When `S_xx` is singular, Mathlib's inverse
is `0`, and so is `D`; the results that use `D` assume `S_xx` invertible.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.1.
