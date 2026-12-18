# Latent component of the confounders

`w = z - D x`, the part of the confounders `z` that
the covariates `x` do not predict linearly. For the projection coefficient `D = E[z xᵀ] E[x xᵀ]⁻¹`
it is orthogonal to `x` (`E[w xᵀ] = 0`) when the entries of `x xᵀ` and `z xᵀ` are integrable and
`E[x xᵀ]` is invertible (`secondMoment_latentResidual`).

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 2.1.
