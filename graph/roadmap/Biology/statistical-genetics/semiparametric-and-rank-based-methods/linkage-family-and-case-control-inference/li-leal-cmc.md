# Li-Leal combined multivariate and collapsing method

Collapsing rare variants into a carrier indicator and testing it jointly with common variants by Hotelling's statistic gives an asymptotically chi-square test; whether collapsing gains power depends on the alternative.

Let a region contain rare variants collapsed into $C_i=\mathbb{1}\{\text{individual } i \text{ carries a rare allele}\}$ and common variants $X_{i1},\dots,X_{ik}$, let $n_1$ cases and $n_0$ controls be independent samples, and let $W=(C,X_1,\dots,X_k)$ have a common positive definite covariance in both groups under the null, estimated by the pooled covariance $S$.

**Theorem (Li and Leal, 2008).** Under the hypotheses above the combined multivariate and collapsing statistic

$$
T^2=\frac{n_1n_0}{n_1+n_0}\,(\bar W_1-\bar W_0)^\top S^{-1}(\bar W_1-\bar W_0),\qquad W=(C,X_1,\dots,X_k),
$$

is asymptotically $\chi^2_{k+1}$ under no association as $n_1,n_0\to\infty$. Whether collapsing gains power relative to testing variants separately depends on the alternative: neutral or weak-effect variants with substantial carrier frequency dilute the carrier contrast. The source quantifies the gains by simulation; no general power ordering is claimed.

## Depends on

None.

## Proof depends on

- [The Cochran–Armitage trend test is asymptotically χ²₁](../../association-tests/cochran-armitage-trend-test/tendsto-in-distribution-ca-stat.md)
- [SKAT variance-component score statistic](../../association-tests/skat-variance-component-test/skat-q.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Collapsing indicator for rare variants.
2. Hotelling T^2 joint test with common variants.
3. Noncentrality comparison and power.

## Sources

- [B. Li and S. M. Leal, *Methods for detecting associations with rare variants for common diseases: application to analysis of sequence data*, American Journal of Human Genetics 83 (2008), 311-321](https://doi.org/10.1016/j.ajhg.2008.06.024)
