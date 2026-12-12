# Subset-based meta-analysis (ASSET)

Maximizing the standardized fixed-effect statistic over all non-empty subsets of studies identifies an associated subset, with a null p-value from a tail approximation that accounts for overlapping samples.

Let $K$ studies or traits have z-statistics $Z_1,\dots,Z_K$ with known null correlation matrix, and for each non-empty subset $S$ let $Z(S)=\sum_{k\in S}\sqrt{n_k}Z_k/\sqrt{\sum_{k\in S}n_k}$ adjusted for overlap to unit variance.

**Theorem (Bhattacharjee et al., 2012).** Under the hypotheses above the subset statistic

$$
Z_{\max}=\max_{\emptyset\ne S\subseteq\{1,\dots,K\}}|Z(S)|
$$

has a null tail probability approximated by a discrete local-correlation formula for the maximum of a Gaussian field indexed by subsets, giving valid p-values and the maximizing subset as the inferred set of associated studies.

## Depends on

None.

## Proof depends on

- [Stouffer's method](../../../../Probability/hypothesis-testing/meta-analysis/has-law-stouffer-statistic.md)
- [Fixed-effects meta-analysis as a likelihood-ratio test](../../association-tests/two-stage-genome-wide-association-designs/genome-wide-scans-meta-analysis-and-multiple-testing/genome-wide-association-meta-analysis/fixed-effects-meta-analysis-as-a-likelihood-ratio-test.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Subset statistics and their correlations.
2. Maximum over subsets and its null distribution.
3. Tail approximation and subset selection.

## Sources

- [S. Bhattacharjee et al., *A subset-based approach improves power and interpretation for the combined analysis of genetic association studies of heterogeneous traits*, American Journal of Human Genetics 90 (2012), 821-835](https://doi.org/10.1016/j.ajhg.2012.03.015)
