# Lin-Zeng efficiency of summary-statistic meta-analysis

Meta-analysing study-specific estimates by inverse-variance weighting is asymptotically as efficient as maximum likelihood on the pooled individual-level data, so summary statistics lose no efficiency.

Let $K$ independent studies have regular parametric likelihoods sharing a parameter $\beta$ and having study-specific nuisance parameters $\eta_k$, with sample sizes $n_k\to\infty$ proportionally and positive definite information, and let $\hat\beta_k$ be study MLEs with estimated covariances $\hat V_k$.

**Theorem (Lin and Zeng, 2010).** Under the hypotheses above the inverse-variance-weighted estimator

$$
\hat\beta_{\mathrm{IVW}}=\Bigl(\sum_k\hat V_k^{-1}\Bigr)^{-1}\sum_k\hat V_k^{-1}\hat\beta_k
$$

has the same asymptotic distribution as the MLE of $\beta$ from the pooled individual-level likelihood with study-specific nuisance parameters.

## Depends on

None.

## Proof depends on

- [Gaussian law of the pooled fixed-effects estimate](../../association-tests/two-stage-genome-wide-association-designs/has-law-correlated-fixed-effect-summary.md)
- [Fixed-effects meta-analysis as a likelihood-ratio test](../../association-tests/two-stage-genome-wide-association-designs/genome-wide-scans-meta-analysis-and-multiple-testing/genome-wide-association-meta-analysis/fixed-effects-meta-analysis-as-a-likelihood-ratio-test.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Study-specific likelihoods and common parameters.
2. Asymptotic covariance of pooled MLE versus IVW combination.
3. Equality of asymptotic efficiency.

## Sources

- [D. Y. Lin and D. Zeng, *On the relative efficiency of using summary statistics versus individual-level data in meta-analysis*, Biometrika 97 (2010), 321-332](https://doi.org/10.1093/biomet/asq006)
