# Shares of trait variance under the pleiotropic scaling model

The pleiotropic scaling
model of Eyre-Walker, *PNAS* 107 (2010), 1752–1756,
https://doi.org/10.1073/pnas.0906182107, Model equations 1, 3, 6 and 7, Results and Discussion.

For `0 < Nₑ`, `0 < c`, `0 ≤ τ`, `0 ≤ σ`, and a measurable `g`, nonnegative on `(0, ∞)` with
`∫_{(0,∞)} g = 1`, such that `g(S) * varianceWeight τ S x` is integrable in `S > 0` for each `x
∈ (0, 1)` and jointly on `(0, ∞) × (0, 1)`, and with `0 < baseTotal g τ`, the following hold.
The genotype fitnesses are `1 - n S / (4 Nₑ)`. For `S > 0`, `effectSecondMoment fitness τ σ S =
(1 + σ²) S^(2τ)`. For `S ≥ 0` and `0 < x < 1`, `selectionGreen (-S/2) p x / p` tends to
`mutationSojourn S x` as `p → 0⁺`, and `mutationSojourn S x` equals `2 (e^(-Sx) - e^(-S)) / ((1
- e^(-S)) x (1 - x))` for `S > 0` and `2 / x` for `S = 0`. Also `traitSpectrum g c τ σ x fitness
= c (1 + σ²) baseSpectrum g τ x` and `traitTotal g c τ σ fitness = c (1 + σ²) baseTotal g τ`. So
`normalizedSpectrum g c τ σ x fitness = baseSpectrum g τ x / baseTotal g τ` does not depend on
`σ`, and for `τ = 1` it equals the fitness case with `τ = 1`, `σ = 0`.

A stationary diploid Wright–Fisher population has semidominant deleterious alleles with
fitnesses `1, 1-s, 1-2s` and additive trait effects `0,z,2z`, where `S = 4 Nₑ s` and
`z = δ S^τ (1+ε)`. The trait is not itself selected. The product noise law gives independent
Gaussian noise and an independent fair sign (fixed positive sign for the fitness comparison).
The conditional moment is specified at each positive strength by integrating this law.
The entrance normalization of the existing diffusion Green function specifies mutation input.
This is an analytic diffusion/balance statement, without constructing a stochastic population.

The density and integrability assumptions ensure finite variance; positive noise-free total
variance makes normalization meaningful. They do not assume the claimed moment or spectrum.
At `τ=0` the full effect law is independent of strength. For Gamma shape `0.20` and means
`30` and `3000`, at every frequency cutoff `a ∈ (0,1)`, nearly-neutral strengths `S ≤ 1`
supply more than half the variance above `a`. For each such cutoff and each of these means,
the high-frequency share is antitone in shape on the explicit interval `[0.20, ∞)`.
These Gamma refinements make precise the neutral/nearly-neutral interpretation and the
shape comparison accompanying the source's Figure 3.

For `τ=1` in the Gamma family with shape `0.20`, for every cutoff `a ∈ (0,1)` there is
a positive large-mean threshold `M`, allowed to depend on `a`, such that all `m ≥ M`
put more than half the total variance at frequencies `(0,a)` and strengths `S > 1`.
The variance share at common frequencies `[a,1)` is less than half. Thus the rare-frequency
concentration holds for arbitrarily small positive cutoffs. Strong selection means `S > 1`,
the scaled drift/selection boundary, and 'most' means strictly more than half.
