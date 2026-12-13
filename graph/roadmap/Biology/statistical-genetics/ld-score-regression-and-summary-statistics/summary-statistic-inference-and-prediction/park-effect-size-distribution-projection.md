# Park et al. projection of discoveries from the effect-size distribution

Given the distribution of effect sizes of susceptibility loci, the expected number of discoveries and the variance explained in a study of size $N$ are explicit integrals of power against that distribution.

Let $M$ independent susceptibility loci have standardized effects drawn from a distribution $F$, let each be tested at level $\alpha$ with power $\pi(N,\beta)=\Phi(\sqrt N|\beta|-z_{\alpha/2})+\Phi(-\sqrt N|\beta|-z_{\alpha/2})$, and let a locus with effect $\beta$ explain variance $\beta^2$.

**Theorem (Park et al., 2010).** Under the hypotheses above

$$
\mathbb{E}[\#\text{discoveries}]=M\int\pi(N,\beta)\,dF(\beta),\qquad \mathbb{E}[\text{variance explained}]=M\int\beta^2\,\pi(N,\beta)\,dF(\beta).
$$

Fitting $F$ to discovered loci corrected for their detection power gives projections showing diminishing returns of larger sample sizes.

## Depends on

None.

## Proof depends on

- [Sampling law of marginal effect estimates in a linkage-disequilibrium region](../../genomic-prediction-from-summary-statistics/sampling-law-of-regional-marginal-effect-estimates.md)
- [Fixed-effects meta-analysis as a likelihood-ratio test](../../association-tests/two-stage-genome-wide-association-designs/genome-wide-scans-meta-analysis-and-multiple-testing/genome-wide-association-meta-analysis/fixed-effects-meta-analysis-as-a-likelihood-ratio-test.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Effect-size distribution and power of detection.
2. Expected discoveries and variance explained as integrals.
3. Projection as a function of sample size.

## Sources

- [J.-H. Park, S. Wacholder, M. H. Gail, U. Peters, K. B. Jacobs, S. J. Chanock and N. Chatterjee, *Estimation of effect size distribution from genome-wide association studies and implications for future discoveries*, Nature Genetics 42 (2010), 570-575](https://doi.org/10.1038/ng.610)
