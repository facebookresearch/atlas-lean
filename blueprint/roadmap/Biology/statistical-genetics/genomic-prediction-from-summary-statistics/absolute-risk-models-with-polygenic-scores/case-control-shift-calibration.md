# Case Control shift calibration

Exact Gaussian case-law shift and calibration for true and estimated log-risk scores.
The true score has positive log-risk-scale variance `v`. The measurable scores `(E, T)` are
jointly Gaussian, and `E` has positive population variance. With `m = P[E]`, `s² = Var[E; P]`,
`c = cov[E, T; P]`, and `r = c / sqrt(s²)`, the case mean shifts by `v` for `T` and by `c` for
`E`. The estimated-score log density ratio has slope `c / s²`; multiplying `E` by that factor
produces variance and case mean shift `r²`. Here `r` is not the correlation coefficient.
The AUC formulas retain the orientation of `E` and count ties as one half, including the
constant calibrated score when `c = 0`. Measurability makes the event and score laws explicit.

The disease interpretation is approximate: a rare disease has risk approximately `exp T`,
and controls approximately follow the population law. This is not an exact Bernoulli model:
a nondegenerate Gaussian has positive probability of `T > 0`, where `exp T > 1`, however small
its mean. Risk and log-odds interpretations of the calibration factor inherit this approximation.
The discussion of adding signal or noise SNPs is qualitative and assumes no SNP-level model.
The centered Gaussian tilt prerequisite is
`MathlibExt.Probability.Statistics.Contiguity.gaussianReal_withDensity_exp`.

## Sources

- N. Chatterjee, J. Shi and M. García-Closas, "Developing and evaluating polygenic risk prediction models for stratified disease prevention", Nature Reviews Genetics 17 (2016), 392–406, Box 2, https://doi.org/10.1038/nrg.2016.27.
