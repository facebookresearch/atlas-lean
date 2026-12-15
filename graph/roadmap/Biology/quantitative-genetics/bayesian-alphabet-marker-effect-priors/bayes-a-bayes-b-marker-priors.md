# Distributional identities of the BayesA and BayesB priors

There are finitely many nonempty
segments, real degrees of freedom `ν > 0`, variance scale `s2 > 0`, and `π ∈ [0,1]`.
BayesA is the `π = 0` instance of the independently generated segment hierarchy.
Each coordinate marginal, including a scalar segment, is `√s2 t_ν`,
with the ratio of its density to every centered normal density `N(0, σ2)`,
`σ2 > 0`, tending to infinity as the effect tends to positive infinity;
its variance conditional has degrees of freedom `ν+d` and scale
`(ν s2 + gᵀg)/(ν+d)`. Disintegration identities specify conditional versions.

BayesB has zero variance and zero effects on the same event almost surely, of
probability `π`. For positive residual variance, the same variance conditional
remains valid given data and the effects. Its specified alternating Gibbs step
is trapped at zero when `π > 0`. The displayed collapsed independence
Metropolis–Hastings step preserves the variance posterior and can leave zero
when `π < 1`; drawing effects afterward reconstructs the joint posterior.
Other segments are held fixed during this single-segment data update.
This states distributional identities, not a quantitative shrinkage comparison.

## Sources

- T. H. E. Meuwissen, B. J. Hayes and M. E. Goddard, "Prediction of total genetic value using genome-wide dense marker maps", Genetics 157 (2001), 1819–1829, https://doi.org/10.1093/genetics/157.4.1819.
