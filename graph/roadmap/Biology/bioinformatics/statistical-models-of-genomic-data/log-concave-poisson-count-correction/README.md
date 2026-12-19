# Log-concave Poisson count correction

Per-base read counts from ChIP-seq, DNase-seq and RNA-seq are far more overdispersed than the Poisson model assumed by most downstream tools, and no standard parametric mixture fits them. Modelling the latent log-rates nonparametrically as log-concave and then mapping counts quantile by quantile onto a Poisson distribution gives an assay-independent preprocessing step that generalizes read de-duplication.

- [Concave Sequences](concave-sequences.md)
- [Is Maximum Likelihood Estimate](is-maximum-likelihood-estimate.md)
- [Is Concave Projection](is-concave-projection.md)
- [Is Accelerated Proximal Ascent](is-accelerated-proximal-ascent.md)
- [Poisson log-concave read-count model and quadrature estimation](poisson-log-concave-model.md)
- [Poisson log-concave compound model for read counts](poisson-log-concave-compound-model-for-read-counts.md)
- [Quadrature marginal of the Poisson log-concave model](quadrature-marginal-of-the-poisson-log-concave-model.md)
- [Quadrature log-likelihood of the Poisson log-concave model](quadrature-log-likelihood-of-the-poisson-log-concave-model.md)
- [Poissonization transform of overdispersed counts](poissonization-transform-of-overdispersed-counts.md)
- [Marginal nonneg](marginal-nonneg.md)
- [Mixed Poisson mass identity](marginal-eq-poisson-mixture-real.md)
- [The marginal probability of the compound model](bind-poisson-measure-singleton.md)
- [Normalization](has-sum-marginal.md)
- [Quadrature mixed Poisson mass identity](grid-marginal-eq-poisson-mixture-real.md)
- [The quadrature masses sum to one](has-sum-grid-marginal.md)
- [`ℓ` is a log-likelihood](grid-log-likelihood-eq-sum-log.md)
- [The discrete concavity constraint](antitone-grid-sub-of-concave-on.md)
- [The gradient of the quadrature log-likelihood](has-fderiv-at-grid-log-likelihood.md)
- [The partial derivative](has-deriv-at-grid-log-likelihood-update.md)
