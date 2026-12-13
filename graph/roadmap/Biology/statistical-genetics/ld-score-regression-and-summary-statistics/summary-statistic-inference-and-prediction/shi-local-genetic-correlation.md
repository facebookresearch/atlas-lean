# Local genetic correlation from summary statistics (rho-HESS)

Within an LD block, projecting two traits' z-scores onto leading eigenvectors of the LD matrix gives unbiased estimators of local heritabilities and local genetic covariance, with overlap correction.

Let an LD block contain $p$ SNPs with LD matrix $R=U\Lambda U^\top$, let traits have z-scores $z_1,z_2$ from samples of size $N_1,N_2$ with $N_s$ shared individuals and phenotypic correlation $\rho$, and let $K\le p$ leading eigenpairs with $\lambda_k>0$ be retained.

**Theorem (Shi, Mancuso, Spendlove and Pasaniuc, 2017).** Under the hypotheses above

$$
\hat\rho_{g,\mathrm{local}}=\frac{1}{\sqrt{N_1N_2}}\Bigl(\sum_{k\le K}\frac{(u_k^\top z_1)(u_k^\top z_2)}{\lambda_k}-\frac{K\,N_s\,\rho}{\sqrt{N_1N_2}}\Bigr)
$$

is unbiased for the local genetic covariance up to truncation error, with analogous estimators of local heritabilities and their ratio estimating local genetic correlation.

## Depends on

None.

## Proof depends on

- [Unweighted LD-score regression estimator of heritability](../ld-score-regression/ols-h2-hat.md)
- [Sampling law of marginal effect estimates in a linkage-disequilibrium region](../../genomic-prediction-from-summary-statistics/sampling-law-of-regional-marginal-effect-estimates.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Local quadratic forms in z-scores.
2. Expectations under the local polygenic model with overlap.
3. Truncated-eigen estimators of local covariance and correlation.

## Sources

- [H. Shi, N. Mancuso, S. Spendlove and B. Pasaniuc, *Local genetic correlation gives insights into the shared genetic architecture of complex traits*, American Journal of Human Genetics 101 (2017), 737-751](https://doi.org/10.1016/j.ajhg.2017.09.022)
