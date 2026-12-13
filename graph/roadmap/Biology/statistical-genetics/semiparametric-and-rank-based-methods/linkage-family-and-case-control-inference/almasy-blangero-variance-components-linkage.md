# Variance-components linkage analysis

Modelling pedigree covariance as polygenic plus a QTL term proportional to estimated IBD at a map position gives a likelihood ratio linkage test whose null law is the boundary 50:50 chi-square mixture.

Let a quantitative trait in $K$ independent pedigrees of bounded size satisfy $y\sim N(X\beta,\Omega(x))$ at a fixed map position $x$, with $\Omega(x)=2\Phi\sigma_g^2+\hat\Pi(x)\sigma_q^2+I\sigma_e^2$, kinship matrix $\Phi$ and estimated IBD-proportion matrix $\hat\Pi(x)$; assume interior nuisance parameters ($\sigma_g^2>0$, $\sigma_e^2>0$), $K\to\infty$, and that the Fisher information for $(\beta,\sigma_g^2,\sigma_q^2,\sigma_e^2)$ at $\sigma_q^2=0$, normalized by $K$, converges to a positive definite matrix (in particular $\hat\Pi(x)$ is not a linear combination of $2\Phi$ and $I$).

**Theorem (Almasy and Blangero, 1998).** Under the hypotheses above the likelihood ratio statistic for $H_0:\sigma_q^2=0$ satisfies

$$
2\bigl(\ell(\hat\theta)-\ell(\hat\theta_0)\bigr)\Rightarrow\tfrac12\chi^2_0+\tfrac12\chi^2_1,
$$

giving a linkage test at the fixed position $x$; LOD equals the statistic divided by $2\ln10$. The supremum over a scanned set of positions has a different null law.

## Depends on

None.

## Proof depends on

- [Self-Liang chi-bar-square law of the likelihood ratio test on the boundary](../../mixed-models-and-correction-for-confounding/variance-component-estimation-theory/self-liang-boundary-lrt.md)
- [Malécot's identity-by-descent model](../../../quantitative-genetics/genomic-relationship-matrices/ibdmodel.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multivariate normal pedigree model with a QTL component.
2. IBD estimation at map positions.
3. LRT and its boundary null distribution.

## Sources

- [L. Almasy and J. Blangero, *Multipoint quantitative-trait linkage analysis in general pedigrees*, American Journal of Human Genetics 62 (1998), 1198-1211](https://doi.org/10.1086/301844)
