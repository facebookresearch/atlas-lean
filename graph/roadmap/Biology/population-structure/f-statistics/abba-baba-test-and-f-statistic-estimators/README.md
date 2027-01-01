# ABBA–BABA test and f-statistic estimators

## Site patterns

- [Probability of a derived-allele configuration](config-prob.md)
- [Expectation under independent haplotype sampling](sample-expect.md)
- [Unpolarized ABBA site-pattern indicator](abba.md)
- [Unpolarized BABA site-pattern indicator](baba.md)
- [Polarized ABBA site-pattern indicator](abba-pol.md)
- [Polarized BABA site-pattern indicator](baba-pol.md)
- [Configuration probabilities sum to one](sum-config-prob.md)
- [Sampling expectation of a product factorizes](sample-expect-prod.md)
- [Additivity of the sampling expectation](sample-expect-add.md)
- [Sampling expectation commutes with subtraction](sample-expect-sub.md)
- [Sampling expectation is an expectation of independent indicators](integral-eq-sample-expect.md)
- [ABBA–BABA site-pattern identity](baba-sub-abba.md)
- [ABBA–BABA identity](sample-expect-baba-sub-abba.md)
- [Expected polarized ABBA–BABA difference](sample-expect-baba-pol-sub-abba-pol.md)
- [ABBA–BABA equals the f4-statistic](integral-sample-expect-baba-sub-abba.md)

## The qpAdm model equation

- [Linearity of the f4-statistic in its first pair](f4-eq-sum-of-sub-eq-sum.md)
- [qpAdm model equation](f4-affine-combination.md)

## The qpWave rank bound

- [qpWave matrix of f4-statistics](f4-matrix.md)
- [qpWave rank bound](rank-f4-matrix-le.md)

## Unbiased estimators under binomial sampling

- [Unbiased heterozygosity estimator](het-hat.md)
- [Unbiased f2 estimator](f2-hat.md)
- [Unbiased f3 estimator](f3-hat.md)
- [f4 estimator](f4-hat.md)
- [Estimator of Hudson's $F_{ST}$ denominator](hudson-den-hat.md)
- [Hudson's $F_{ST}$ denominator at one site](hudson-den.md)
- [Hudson's $F_{ST}$ (ratio of averages)](hudson-fst.md)
- [Hudson's numerator is at most the denominator](sq-sub-le-hudson-den.md)
- [Hudson's $F_{ST}$ lies between 0 and 1](hudson-fst-mem-icc.md)
- [Sample allele frequency is unbiased](integral-div-of-has-law-binomial.md)
- [Unbiased heterozygosity](integral-het-hat.md)
- [Unbiased f2 estimator under binomial sampling](integral-f2-hat.md)
- [Unbiased f3 estimator under binomial sampling](integral-f3-hat.md)
- [Unbiased f4 estimator under binomial sampling](integral-f4-hat.md)
- [Hudson's denominator is unbiased](integral-hudson-den-hat.md)
- [Unbiasedness of the summed f2 estimator](integral-sum-f2-hat.md)
- [Unbiasedness of the summed Hudson denominator estimator](integral-sum-hudson-den-hat.md)
- [Hudson's $F_{ST}$ as a ratio of expected sums](integral-sum-div-integral-sum.md)

## Drift-model corollaries

- [The unpolarized D-statistic numerator vanishes on a tree](integral-sample-expect-abba-eq-baba.md)
- [qpAdm model equation in the drift model](f4-affine-combination-2.md)
- [Frequencies mix like lineage weights in the drift model](freq-eq-sum-of-weight-eq-sum.md)

- [Conditioning on an ascertainment event can correlate drift increments](ascertainment-as-conditioning-breaks-the-second.md)
## Standard errors from blocks of loci

The delete-one-block jackknife covariance of $B \ge 2$ block values is [a scaled sample covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/jack-cov-eq.md) of the blocks, so it is $0$ exactly when all block values are equal; for independent, identically distributed blocks, $B$ times it is [strongly consistent](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/ae-tendsto-card-smul-jack-cov.md) for their covariance. Neither statement covers dependent blocks.

**Means over linked loci.** Let $Z_i$ be the real summary at locus $i\ge 0$ on a common
probability space. Suppose the summaries are square-integrable with common mean $m$ and
$\operatorname{Cov}(Z_i,Z_{i+h})=\gamma(h)=\operatorname{Cov}(Z_0,Z_h)$ for all integers
$i,h\ge 0$. If $\sum_{h=0}^{\infty}|\gamma(h)|<\infty$, the genome average consistently estimates
$m$. For a vector of summaries the scalar conclusions apply to each coordinate satisfying
these hypotheses. This gives consistency, not a central limit theorem. Using a mixing
assumption here requires a separate argument for the covariance bound.

- [Variance bound for a mean with summable autocovariances](variance-mean-le.md)
- [Mean-square consistency under summable autocovariances](tendsto-integral-sq-mean-sub.md)
- [Consistency in probability under summable autocovariances](tendsto-in-measure-mean.md)
- [Joint consistency of finitely many sample means under summable autocovariances](tendsto-in-measure-mean-pi.md)

- [Consistency, delta variance and weak-denominator behavior of the f4 ratio](statistical-behavior-of-the-f4-ratio-estimate.md)

- [Genome-wide f-statistics at linked loci and their standard errors](genome-wide-f-statistics-and-their-standard-errors.md)
- [Goodness of fit of a qpGraph model and its limits](qp-graph-goodness-of-fit-and-model-ambiguity.md)
- [Chi-square limit of the qpWave rank statistic for independent blocks](chi-square-limit-of-the-qpwave-rank-statistic.md)
- [The qpWave rank test detects a larger rank](consistency-of-the-qpwave-rank-test.md)
- [The f-branch statistic](f-branch-statistic.md)
- [Polarized Totals](polarized-totals.md)
- [Unpolarized Totals](unpolarized-totals.md)
- [Trio Order](trio-order.md)
- [Trio Pair](trio-pair.md)
- [Positive Pair Sums](positive-pair-sums.md)
- [Signed D](signed-d.md)
- [Ordered D](ordered-d.md)
- [Minimum D](minimum-d.md)
- [Frequency counts minimum d](frequency-counts-minimum-d.md)
- [Frequency-based ABBA–BABA counts and the minimum D statistic of a trio](frequency-based-abba-baba-counts-and-dmin.md)
## Asymptotic normality of the D-statistic
- [Asymptotic normality of the D-statistic](asymptotic-normality-of-the-d-statistic/README.md)
- [Archaic introgression detection](archaic-introgression-detection/README.md)
