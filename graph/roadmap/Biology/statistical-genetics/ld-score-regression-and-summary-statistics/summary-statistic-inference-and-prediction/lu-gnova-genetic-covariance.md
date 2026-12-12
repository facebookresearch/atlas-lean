# GNOVA genetic covariance from summary statistics

A method-of-moments estimator using a reference LD matrix gives an unbiased estimate of genetic covariance between two traits from summary statistics, with an explicit correction for sample overlap.

Let traits have z-scores $z_1,z_2$ over $M$ SNPs from samples of sizes $N_1,N_2$ with $N_s$ shared individuals and phenotypic correlation $\rho$, let $R$ be the LD matrix, and assume the infinitesimal model with genetic covariance $\rho_g$.

**Theorem (Lu et al., 2017).** Under the hypotheses above

$$
\mathbb{E}\,z_1^\top z_2=\frac{\sqrt{N_1N_2}\,\rho_g}{M}\operatorname{tr}(R^2)+\frac{N_s\,\rho}{\sqrt{N_1N_2}}\operatorname{tr}(R),
$$

so subtracting the overlap term and dividing by $\sqrt{N_1N_2}\operatorname{tr}(R^2)/M$ gives an unbiased estimator of $\rho_g$, with closed-form variance; annotation-stratified versions follow by restricting traces.

## Depends on

None.

## Proof depends on

- [Unweighted LD-score regression estimator of heritability](../ld-score-regression/ols-h2-hat.md)
- [Expected association statistic under stratification](../ld-score-regression/integral-chi-sq-strat.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-trait polygenic model and z-score cross-products.
2. Moment equations with LD and overlap terms.
3. Unbiasedness and variance.

## Sources

- [Q. Lu, B. Li, D. Ou, M. Erlendsdottir, R. L. Powles, T. Jiang, Y. Hu, D. Chang, C. Jin, W. Dai, Q. He, Z. Liu, S. Mukherjee, P. K. Crane and H. Zhao, *A powerful approach to estimating annotation-stratified genetic covariance via GWAS summary statistics*, American Journal of Human Genetics 101 (2017), 939-964](https://doi.org/10.1016/j.ajhg.2017.11.001)
