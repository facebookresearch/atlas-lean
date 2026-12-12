# Summary-data-based Mendelian randomization (SMR) test

Combining an eQTL and a GWAS z-statistic at the same variant, the SMR statistic is approximately chi-square with one degree of freedom under no effect of expression on the trait.

Let $z_{zx}$ and $z_{zy}$ be z-statistics of a variant for gene expression and for a trait from independent samples, with true effects $b_{zx}\ne0$ and $b_{zy}$, so the Wald ratio $b_{xy}=b_{zy}/b_{zx}$ is the causal effect under a single-instrument model.

**Theorem (Zhu et al., 2016).** Under the hypotheses above the delta-method test of $b_{xy}=0$ uses

$$
T_{\mathrm{SMR}}=\frac{z_{zx}^2\,z_{zy}^2}{z_{zx}^2+z_{zy}^2},
$$

which is approximately $\chi^2_1$ under $b_{xy}=0$ when $z_{zx}$ is large; heterogeneity across variants is assessed separately.

## Depends on

None.

## Proof depends on

- [Wald ratio identity](../../mendelian-randomization/covariance-div-covariance.md)
- [HEIDI-outlier test for pleiotropic instruments](../../mendelian-randomization/heidi-outlier-test-for-pleiotropic-instruments.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Wald ratio from two summary statistics.
2. Delta-method variance of the ratio.
3. Approximate chi-square_1 null of T_SMR.

## Sources

- [Z. Zhu, F. Zhang, H. Hu, A. Bakshi, M. R. Robinson, J. E. Powell, G. W. Montgomery, M. E. Goddard, N. R. Wray, P. M. Visscher and J. Yang, *Integration of summary data from GWAS and eQTL studies predicts complex trait gene targets*, Nature Genetics 48 (2016), 481-487](https://doi.org/10.1038/ng.3538)
