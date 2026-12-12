# Astle-Balding structure and cryptic relatedness in association tests

With a known genotype variance, population structure and cryptic relatedness make the null mean of the trend statistic equal to a kinship-weighted contrast ratio; correcting by that ratio, as a mixed model does, restores null mean one.

Let $n_1\ge1$ cases and $n_0\ge1$ controls have additively coded genotypes $x$ at a null SNP with common mean and covariance $\sigma^2K$, $\sigma^2>0$ known, where $K=2\Phi$ is the relationship matrix with unit diagonal (non-inbred individuals), let $c\in\mathbb{R}^n$ have entries $1/n_1$ for cases and $-1/n_0$ for controls with $c^\top Kc>0$, and let $T=(c^\top x)^2/(\sigma^2c^\top c)$ be the trend statistic computed as if individuals were unrelated.

**Theorem (Astle and Balding, 2009).** Under the hypotheses above, since $c^\top\mathbf{1}=0$, $\mathbb{E}\,c^\top x=0$ and $\operatorname{Var}(c^\top x)=\sigma^2c^\top Kc$, so exactly

$$
\mathbb{E}\,T=\frac{c^\top Kc}{c^\top c},
$$

which exceeds one exactly when $c^\top(K-I)c>0$, i.e. when $n_1^{-2}\sum_{i\ne j\in\text{cases}}K_{ij}+n_0^{-2}\sum_{i\ne j\in\text{controls}}K_{ij}>2(n_1n_0)^{-1}\sum_{i\in\text{cases},j\in\text{controls}}K_{ij}$. The corrected statistic $T_K=(c^\top x)^2/(\sigma^2c^\top Kc)$ has null mean one; it is exactly $\chi^2_1$ if $c^\top x$ is Gaussian, and asymptotically $\chi^2_1$ when a central limit theorem applies to $c^\top x/\sqrt{\sigma^2c^\top Kc}$ (for example many SNP-independent individuals). A single genomic-control factor cannot correct SNP-specific inflation.

## Depends on

None.

## Proof depends on

- [Genomic control inflation factor](../../association-tests/two-stage-genome-wide-association-designs/genome-wide-scans-meta-analysis-and-multiple-testing/genome-wide-association-meta-analysis/genomic-control-inflation-factor.md)
- [The GRM is unbiased for twice the kinship](../../../quantitative-genetics/genomic-relationship-matrices/integral-grm.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Kinship model for structure and relatedness.
2. Variance inflation of trend statistics.
3. Correction by kinship-based mixed models.

## Sources

- [W. Astle and D. J. Balding, *Population structure and cryptic relatedness in genetic association studies*, Statistical Science 24 (2009), 451-471](https://doi.org/10.1214/09-STS307)
