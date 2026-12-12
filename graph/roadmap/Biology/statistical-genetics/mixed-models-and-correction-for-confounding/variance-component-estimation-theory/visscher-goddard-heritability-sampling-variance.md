# Visscher-Goddard sampling variance of heritability estimates

For heritability estimated from a relationship matrix, the sampling variance is approximately two divided by the squared sample size times the variance of off-diagonal relationships, unifying pedigree and marker designs.

Let $N$ individuals have standardized phenotypes $y\sim N(0,h^2A+(1-h^2)I)$ with relationship matrix $A$ (unit diagonal) whose off-diagonal entries have empirical variance $\operatorname{var}(A_{ij})>0$, let $N\to\infty$ with $N^2\operatorname{var}(A_{ij})\to\infty$, and let $h^2$ be estimated near $h^2=0$ by unconstrained Haseman–Elston regression or REML (no truncation at the boundary).

**Theorem (Visscher and Goddard, 2015).** Under the hypotheses above

$$
\operatorname{var}(\hat h^2)\approx\frac{2}{N^2\operatorname{var}(A_{ij})}.
$$

If all off-diagonal relationships vanish ($A=I$), $h^2$ is not identified. For unrelated individuals with marker relationships, $\operatorname{var}(A_{ij})\approx1/M_e$, giving $\operatorname{var}(\hat h^2)\approx2M_e/N^2$.

## Depends on

None.

## Proof depends on

- [Haseman–Elston estimator](../../greml-and-haseman-elston-estimation-of-snp-herit/he-estimate.md)
- [Consistency of Haseman–Elston regression](../../greml-and-haseman-elston-estimation-of-snp-herit/tendsto-measure-abs-he-estimate-sub-ge.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. HE regression as a weighted regression on relationships.
2. Variance of the slope in terms of var(A_ij).
3. Equivalence with REML information at small h^2.

## Sources

- [P. M. Visscher and M. E. Goddard, *A general unified framework to assess the sampling variance of heritability estimates using pedigree or marker-based relationships*, Genetics 199 (2015), 223-232](https://doi.org/10.1534/genetics.114.171017)
