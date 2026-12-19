# The Darmois transform gives independent uniform components

Let $n\ge 1$ and let $X$ be an $\mathbb R^n$-valued random vector with a density with respect to Lebesgue measure. For its Darmois transform $g$, the coordinates of $g(X)$ are mutually independent and each has the uniform law on $[0,1]$. In particular, $g(X)$ belongs to $(0,1)^n$ almost surely.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Probability density function of a random variable](../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [Darmois transform by successive conditional distribution functions](darmois-conditional-cdf-transform.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Lebesgue measure on the unit interval](../../../../MeasureTheory/lp-spaces/reverse-h-lder-inequality/icc01.md)
- [Lebesgue measure on $(0,1)$](../../../../MeasureTheory/lp-spaces/weak-convergence-in-lp-spaces/bounded-almost-everywhere-convergent-sequences/i01.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Existence of regular conditional distributions (kernel form)](../../../../Probability/foundations/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Ae mem good Set](../../../../Probability/distributions/distribution-functions/probability-density-functions/ae-mem-good-set.md)
- [Cond Distrib ae eq with Density cond Density](../../../../Probability/distributions/distribution-functions/probability-density-functions/cond-distrib-ae-eq-with-density-cond-den.md)
- [Measure singleton and continuous cdf](../../../../Probability/distributions/distribution-functions/probability-density-functions/measure-singleton-and-continuous-cdf.md)
- [Probability integral transform](../../../../Probability/distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)
- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)
- [Map fst with Density](../../../../Probability/distributions/distribution-functions/probability-density-functions/map-fst-with-density.md) for absolute continuity of each prefix marginal, the law of $X_{\le k}$, which the conditional density of $X_k$ given $X_{<k}$ needs.
- [Cond Density](../../../../Probability/distributions/distribution-functions/probability-density-functions/cond-density.md)
- [Lintegral comp eq lintegral cond Density](../../../../Probability/distributions/distribution-functions/probability-density-functions/lintegral-comp-eq-lintegral-cond-density.md) for the conditional-transfer step: the joint law of the earlier inputs $X_{<k}$ and the new coordinate is computed by integrating over the conditional density.
- [Partial integrals of jointly measurable functions against an s-finite measure are measurable](../../../../Biology/epidemiology/stochastic-epidemic-models/stochastic-sir-epidemic-and-its-law-of-large-num/measurable-lintegral-of-uncurry.md) for joint measurability of the conditional distribution function at the random threshold, for the density version of the kernel.

## Sources

- A. E. Brockwell, [*Universal Residuals: A Multivariate Transformation*](https://pmc.ncbi.nlm.nih.gov/articles/PMC2211730/), accepted author manuscript of the paper in *Statistics & Probability Letters* 77(14) (2007), Theorem 1 and the conditioning argument after (12), restricted to the absolutely continuous case, where the randomized transform of that theorem agrees almost surely with the transform defined here.
- L. Gresele, J. von Kügelgen, V. Stimper, B. Schölkopf and M. Besserve, [*Independent mechanism analysis, a new concept?*](https://proceedings.neurips.cc/paper/2021/file/edc27f139c3b4e4bb29d1cdbc45663f9-Paper.pdf), NeurIPS 2021, §2.1, Definition 2.3, (4) and footnote 3, p. 3, for the independent outputs on the open unit cube.
