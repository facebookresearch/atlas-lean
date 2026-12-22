# Barnyard estimator of the multiplet rate

In a two-species mixing experiment, let $p$ be the probability that a cell is of species A rather than species B, and let $x$ be the observed fraction of cell barcodes containing cells of both species. A cell barcode corresponds to a nonempty partition, and the multiplet rate is the fraction of such partitions that contain at least two cells. The **barnyard estimate** of that rate is

$$\widehat m(p,x) = \frac{x}{2p(1-p)}.$$

The formula is defined for all real $p$ and $x$, using $u/0=0$, so the estimate is $0$ at $p=0$ and $p=1$.

## Remarks

Let $N$ have any law on the nonnegative integers with $\Pr(N\ge 1)>0$. For a fixed number $K\ge1$ of cell barcodes, assume that each barcode's cell count has the law of $N$ conditional on $N\ge1$. Conditional on each count, the cells in that barcode are of species A independently with probability $0<p<1$. Independence between barcodes is not required. The [expected mixed-barcode fraction](integral-mixed-fraction.md) is at least $2p(1-p)m$ for $m=\Pr(N\ge2\mid N\ge1)$. The [bound and its equality case](le-integral-mixed-fraction.md) give equality exactly when $\Pr(N\ge3)=0$. Thus the estimator is [unbiased in that case and otherwise biased upward](integral-barnyard-estimator.md). For [Poisson loading](../../../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/zero-truncated-poisson-distribution/poisson-measure-cond-real-ici-two.md) with mean $\lambda>0$, the bound is [strict and the estimator is biased upward](lt-integral-barnyard-estimator-of-poisso.md). The Poisson multiplet rate $m(\lambda)$ is [increasing in the mean](../../../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/zero-truncated-poisson-distribution/strict-mono-on-poisson-measure-cond-real.md) and has a [small-mean expansion](../../../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/zero-truncated-poisson-distribution/poisson-measure-cond-real-ici-two-sub-is.md).

The source's claims beyond the statement above. Zheng et al. report that the observed multiplet rates were consistent with Poisson loading (Results, “Technical demonstration with cell lines and synthetic RNAs”). In the human–mouse mixtures, they estimated the multiplet rate by doubling the fraction of barcodes with substantial UMI counts for both species (Methods, “Alignment, barcode assignment and UMI counting”). This is the [estimate for $p=1/2$](barnyard-estimator-one-half.md), not an identity for the true rate.

## Sources

- G. X. Y. Zheng et al., “Massively parallel digital transcriptional profiling of single cells”, *Nature Communications* 8 (2017), 14049, Results (“Technical demonstration with cell lines and synthetic RNAs”) and Methods (“Alignment, barcode assignment and UMI counting”), <https://doi.org/10.1038/ncomms14049>.
