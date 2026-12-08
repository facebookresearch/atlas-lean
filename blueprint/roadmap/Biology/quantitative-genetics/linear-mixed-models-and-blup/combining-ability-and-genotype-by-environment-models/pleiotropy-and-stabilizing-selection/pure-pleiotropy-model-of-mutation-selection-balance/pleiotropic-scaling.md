# Shares of trait variance under the pleiotropic scaling model

The pleiotropic scaling
model of Eyre-Walker, *PNAS* 107 (2010), 1752–1756,
https://doi.org/10.1073/pnas.0906182107, Model equations 1, 3, 6 and 7, Results and Discussion.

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
