# High-definition likelihood for genetic correlation

In the high-definition likelihood model, rotating two traits' GWAS z-scores by the eigenvectors of the LD matrix makes distinct modes independent, each pair having an explicit two-by-two covariance in the heritabilities, the genetic covariance and the overlap correlation.

Let two traits have jointly Gaussian GWAS z-score vectors $z_1,z_2$ over $M$ SNPs with LD matrix $R=V\Lambda V^\top$, $z_k\sim N(0,\tfrac{N_kh_k^2}{M}R^2+R)$ and cross-covariance $\tfrac{\sqrt{N_1N_2}\rho_g}{M}R^2+\rho R$ ($\rho$ from sample overlap); retain only eigenvalues $\lambda_i>0$ and assume at least two distinct retained eigenvalues, so that $\lambda_i^2$ and $\lambda_i$ are not proportional across modes and $(h_1^2,h_2^2,\rho_g,\rho)$ are identifiable.

**Theorem (Ning, Pawitan and Shen, 2020).** Under the hypotheses above the rotated statistics $V^\top z_1,V^\top z_2$ are jointly Gaussian with independent modes, and for each retained mode $i$

$$
\operatorname{Var}\bigl((V^\top z_k)_i\bigr)=\frac{N_kh_k^2}{M}\lambda_i^2+\lambda_i,\qquad \operatorname{Cov}\bigl((V^\top z_1)_i,(V^\top z_2)_i\bigr)=\frac{\sqrt{N_1N_2}\,\rho_g}{M}\lambda_i^2+\rho\,\lambda_i.
$$

Hence the joint Gaussian likelihood of $(z_1,z_2)$ factorizes over retained modes, and Ning, Pawitan and Shen estimate $(h_1^2,h_2^2,\rho_g,\rho)$ by maximizing it; the parameters are identifiable when at least two distinct retained eigenvalues occur. No efficiency guarantee is claimed here.

## Depends on

None.

## Proof depends on

- [Unweighted LD-score regression estimator of heritability](../ld-score-regression/ols-h2-hat.md)
- [Sampling law of marginal effect estimates in a linkage-disequilibrium region](../../genomic-prediction-from-summary-statistics/sampling-law-of-regional-marginal-effect-estimates.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Joint z-score model with LD covariance.
2. Eigen-decomposition and likelihood reduction.
3. Efficiency relative to LD-score regression.

## Sources

- [Z. Ning, Y. Pawitan and X. Shen, *High-definition likelihood inference of genetic correlations across human complex traits*, Nature Genetics 52 (2020), 859-864](https://doi.org/10.1038/s41588-020-0653-y)
