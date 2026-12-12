# Pritchard-Przeworski r-squared scaling of indirect association power

For a marker in linkage disequilibrium $r^2$ with a causal variant, the noncentrality of the allelic association test at the marker is $r^2$ times that at the causal variant, so the needed sample size is inflated by $1/r^2$.

Let a case-control sample of size $N$ test a biallelic marker $M$ and a causal biallelic variant $C$ with squared correlation $r^2\in(0,1]$ between allele indicators, let effects be small so allelic tests are asymptotically chi-square with one degree of freedom, and let $\lambda_C$ be the noncentrality at $C$.

**Theorem (Pritchard and Przeworski, 2001).** Under the hypotheses above the noncentrality at the marker is

$$
\lambda_M=r^2\,\lambda_C,
$$

so equal power at $M$ requires sample size $N/r^2$.

## Depends on

None.

## Proof depends on

- [The Cochran–Armitage trend test is asymptotically χ²₁](../../association-tests/cochran-armitage-trend-test/tendsto-in-distribution-ca-stat.md)
- [Sampling law of marginal effect estimates in a linkage-disequilibrium region](../../genomic-prediction-from-summary-statistics/sampling-law-of-regional-marginal-effect-estimates.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Allelic test noncentrality at the causal locus.
2. Effect attenuation by LD at the marker.
3. Sample-size factor 1/r^2.

## Sources

- [J. K. Pritchard and M. Przeworski, *Linkage disequilibrium in humans: models and data*, American Journal of Human Genetics 69 (2001), 1-14](https://doi.org/10.1086/321275)
