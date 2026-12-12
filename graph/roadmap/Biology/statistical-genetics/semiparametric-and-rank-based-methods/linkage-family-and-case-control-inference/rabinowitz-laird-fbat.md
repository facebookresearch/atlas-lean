# Family-based association test by conditioning on sufficient statistics

Conditioning on the minimal sufficient statistic for missing parental genotypes makes offspring genotypes free of allele frequencies and population structure under the null, giving exact family-based association tests.

Let nuclear families have offspring genotypes $X_{ij}$ and traits $T_{ij}$, parental genotypes possibly missing, and let $S_i$ be the minimal sufficient statistic for parental genotypes under the null of no linkage or no association (observed parental genotypes and offspring genotype configuration).

**Theorem (Rabinowitz and Laird, 2000).** Under the hypotheses above the conditional law of offspring genotypes given $(S_i,T_i)$ is known under the null and free of allele frequencies, so

$$
U=\sum_{i,j}T_{ij}\bigl(X_{ij}-\mathbb{E}[X_{ij}\mid S_i]\bigr),\qquad \mathbb{E}[U\mid S,T]=0,
$$

with exact conditional mean zero and computable conditional variance; the exact conditional law of $U$ is obtained by enumerating offspring genotypes given $S$, and families with $\operatorname{Var}(U_i\mid S_i,T_i)=0$ (for instance all $T_{ij}=0$) are uninformative and excluded. For independent families of bounded size with $\operatorname{Var}(U\mid S,T)\to\infty$ and $\max_i\operatorname{Var}(U_i\mid S_i,T_i)/\operatorname{Var}(U\mid S,T)\to0$, the standardized statistic is asymptotically $\chi^2_1$; the test is robust to population admixture.

## Depends on

None.

## Proof depends on

- [Validity of the one-sided TDT](../../family-based-and-pedigree-methods/transmission-disequilibrium-test/is-valid-pvalue-tdt-pvalue.md)
- [Lindeberg–Feller central limit theorem](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Null model and sufficient statistics for missing parents.
2. Conditional distribution of offspring genotypes.
3. FBAT statistic and its null moments.

## Sources

- [D. Rabinowitz and N. Laird, *A unified approach to adjusting association tests for population admixture with arbitrary pedigree structure and arbitrary missing marker information*, Human Heredity 50 (2000), 211-223](https://doi.org/10.1159/000022918)
