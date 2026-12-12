# Gsmr Ratio Approx

The source's Gaussian delta-method working approximation to
`fun ω => ratioEstimate (bXhat ω) (bYhat ω)`. Here `βX`, `βY` are the population marginal
effects estimated by these same GWAS summaries, and `vX`, `vY` are their sampling variances.
The covariance is evaluated at `observed` and then held fixed; the mean vector consists of
the population single-SNP ratios. This defines the Gaussian working approximation rather
than asserting Gaussianity or integrability of the actual noisy-denominator ratios. No
quantitative approximation error or convergence rate is asserted. Zhu et al. (2018), Methods ("The
GSMR method"), state the approximation as `N(1 b_xy, V)`: one common causal effect `b_xy` as the
mean of every ratio, with the entries of `V` written in the population effects; here the mean is the
vector of population single-SNP ratios and `V` uses the observed estimates.
