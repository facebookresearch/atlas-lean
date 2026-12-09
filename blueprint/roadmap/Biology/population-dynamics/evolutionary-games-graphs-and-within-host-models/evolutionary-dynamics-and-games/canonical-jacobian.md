# Jacobian of the canonical equation of host–pathogen coevolution

The matrix of the Fréchet
derivative of `Params.canonicalField` at the traits `x` (the zero matrix where the field is not
differentiable).

Yang, Ma and Zu's version (§3.1.1): the matrix `J₃ = (nᵢ ∂gᵢ/∂xⱼ)` at a singular strategy, with
`n₁ = ½ μ₁ σ₁² S*` and `n₂ = ½ μ₂ σ₂² I*`, which there equals the Jacobian of the canonical
equation. Its displayed entries `n₁ (b'' - β'' I*)`, `n₁ β'' I*`, `-n₂ β'' S*` and
`n₂ (β'' S* - α'')` leave out the terms `-β' ∂I*/∂xⱼ` of `∂g₁/∂xⱼ` and `-β' ∂S*/∂xⱼ` of
`∂g₂/∂xⱼ`; this definition is the Jacobian itself, a correction of those entries.

## Sources

- Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version (PMC9309463): §3.1.1.
