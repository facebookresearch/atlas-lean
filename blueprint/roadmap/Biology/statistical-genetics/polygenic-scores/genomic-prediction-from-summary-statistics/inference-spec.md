# Inference Spec

The Bayesian inference statement for a prior `μ` and a likelihood kernel `κ`: with `ℓ θ b`
the density of `κ θ` with respect to `κ (0, 1, 1)` (the likelihood at zero effects and unit
variances) and `Z b = ∫⁻ ℓ θ b ∂μ`, for almost every `b` under the prior predictive `κ ∘ₘ μ`:
`0 < Z b < ∞`; the posterior `(κ†μ) b` is `μ` with density `ℓ θ b / Z b`, and so is its marginal
on the marker effects; and for each coordinate `j` (each marker effect and both variances)
`gibbsUpdate ((κ†μ) b) j` leaves the posterior invariant and, almost surely, leaves every other
coordinate unchanged.
