# Gsmr Ratio Approx

The source's Gaussian delta-method working approximation to
`fun ω => ratioEstimate (bXhat ω) (bYhat ω)`. Here `βX`, `βY` are the population marginal
effects estimated by these same GWAS summaries, and `vX`, `vY` are their sampling variances.
The covariance is evaluated at `observed` and then held fixed; the mean vector consists of
the population single-SNP ratios. This defines the Gaussian working approximation rather
than asserting Gaussianity or integrability of the actual noisy-denominator ratios. No
quantitative approximation error or convergence rate is asserted.
