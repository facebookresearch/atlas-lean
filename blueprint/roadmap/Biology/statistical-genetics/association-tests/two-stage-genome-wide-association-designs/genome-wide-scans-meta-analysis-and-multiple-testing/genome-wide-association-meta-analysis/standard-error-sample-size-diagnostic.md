# The SE–N diagnostic for quantitative-trait GWAS meta-analysis

For fixed designs, the least-squares normal equations and nonzero residualized genotype give
`SE² = var(β̂) = errorVariance / ∑ᵢ residualᵢ²`. Errors are square-integrable, uncorrelated and
homoscedastic; Gaussianity is unnecessary. The intercept belongs to the adjustment subspace.
The numerator is regression error variance and may be zero, including for an exact fit.

Here the three informal approximations are quantified by a common `0 ≤ δ < 1`:
error variance is relatively close to phenotype variance, residual genotype sum of squares to
variant sample size times genotype variance, and variant sample size to the study maximum.
`phenotypeVariance > 0` is shared across studies using the same phenotype transformation and
least-squares analysis; with covariates it denotes the covariate-adjusted phenotype variance.
The resulting multiplicative variance bounds are `L = (1-δ)/(1+δ)²` and
`U = (1+δ)/(1-δ)²`. Positive-scaling equivariance and monotonicity of the midpoint median give
the median-SE bounds, the normalized equation (1), and the inverse-median-SE line bounds.
Medians are `Multiset.midpointMedian` of the samples, and the allele count is
`PolygenicTransmission.alleleCount`, read as a real number.
At `δ = 0` these are exact equalities, with origin-passing slope
`1 / (c * sqrt phenotypeVariance)`.

The Hardy–Weinberg refinement uses `offspring` and its product law `offspring_apply`:
unimputed allele-count variance is `2*p*(1-p)`, with `p` the smaller allele frequency,
giving equation (2) whenever the supplied genotype variances are those offspring variances.
No nonlinear commutation with the median is assumed. Positive genotype variances exclude
monomorphic variants in this refinement.

`c > 0` is a supplied reference for platform, imputation panel and ancestry; each study's
median inverse genotype standard deviation must agree with it for calibration. An off-band
point implies failure of calibration or at least one quantified approximation, conditional on
the fixed-design moment model.

## Sources

- T. W. Winkler et al., "Quality control and conduct of genome-wide association meta-analyses", Nature Protocols 9 (2014), 1192–1212, SE–N plot, Steps 19–20, Equations (1)–(2) and Table 3, https://doi.org/10.1038/nprot.2014.071.
