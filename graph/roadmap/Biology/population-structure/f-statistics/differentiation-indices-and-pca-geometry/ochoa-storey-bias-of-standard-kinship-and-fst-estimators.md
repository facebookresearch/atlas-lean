# Ochoa and Storey's bias formula for standard kinship and F_ST estimators under arbitrary structure

Under arbitrary population structure, the standard genotype-correlation kinship estimator targets $(\varphi_{jk} - \bar\varphi_j - \bar\varphi_k + \bar\varphi)/(1-\bar\varphi)$ rather than the true kinship $\varphi_{jk}$, and can be negative.

Let $n$ individuals have kinship coefficients $\varphi_{jk}$ relative to the ancestral population, with $\bar\varphi_j = n^{-1}\sum_k\varphi_{jk}$ and $\bar\varphi = n^{-2}\sum_{j,k}\varphi_{jk} \lt 1$, and let genotypes at $m$ independent biallelic loci have ancestral frequencies $p_i \in (0,1)$. Let $\hat\varphi^{\mathrm{std}}_{jk}$ be the standard estimator that centres genotypes by the sample allele frequencies and normalises by $\sum_i \hat p_i(1-\hat p_i)$, computed as a ratio of sums over loci.

**Theorem (Ochoa and Storey, 2021).** As $m \to \infty$,

$$
\hat\varphi^{\mathrm{std}}_{jk} \to \frac{\varphi_{jk} - \bar\varphi_j - \bar\varphi_k + \bar\varphi}{1 - \bar\varphi} \quad \text{almost surely},
$$

so the estimator is biased by an amount depending on the unknown mean kinships. The sign of the bias depends on the sample: for $n$ unrelated noninbred individuals every off-diagonal limit is negative, while two unrelated individuals in a sample dominated by a highly related group have a positive limit although $\varphi_{jk} = 0$. Analogous ratio estimators of $F_{ST}$ are biased unless the independent-subpopulation assumptions hold. The source defines $F_{ST}$ for arbitrary structure as a weighted mean inbreeding coefficient and gives a consistent estimator that uses the minimum average kinship as reference.

## Depends on

- [Genetic relationship matrix entry](../../../quantitative-genetics/genomic-relationship-matrices/grm.md)
- [Kinship coefficient by Malécot's recursion](../../../quantitative-genetics/pedigree-kinship-and-inbreeding/kinship.md)

## Proof depends on

- [Second moment of genotypes in terms of kinship](../../../quantitative-genetics/genomic-relationship-matrices/integral-genotype-mul.md)
- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Kinship model without discrete subpopulations and the generalised definition of $F_{ST}$.
2. Law of large numbers over loci for the centred genotype cross-products and for the normalising sum.
3. Limit of the standard estimator, its bias formula, and the minimum-kinship correction.

## Sources

- [Ochoa and Storey, *Estimating FST and kinship for arbitrary population structures*, PLOS Genetics (2021)](https://doi.org/10.1371/journal.pgen.1009241)
