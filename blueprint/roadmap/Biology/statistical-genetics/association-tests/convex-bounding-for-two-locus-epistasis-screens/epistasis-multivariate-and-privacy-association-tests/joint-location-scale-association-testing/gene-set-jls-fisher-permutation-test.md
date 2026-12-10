# Gene-set JLS-Fisher permutation test

This page concerns gene-based, gene-set and pathway analysis with the joint location-scale (JLS) framework. In this analysis, the per-SNP JLS-Fisher statistics of the SNPs in a gene or gene set are combined into one test. The page says how the combined statistic is calibrated when the SNPs are correlated.

**Setting.** Consider a gene set of $J$ SNPs, indexed by $j$. For SNP $j$, let $p_{\mathrm L,j}$ be the $p$-value of the location test, which is the regression $t$-test of zero genotype slope. Let $p_{\mathrm S,j}$ be the $p$-value of the scale test, which is Levene's test of equal trait variances in the three genotype groups. Then $W_{F,j} = -2\big(\log p_{\mathrm L,j} + \log p_{\mathrm S,j}\big)$ is the JLS-Fisher statistic of SNP $j$.

The **phenotype-permutation distribution** of $\sum_j W_{F,j}$ is its distribution over $K$ replicates. In each replicate, the phenotype values are permuted among the subjects and the genotypes are kept. The empirical $p$-value is the proportion of the $K$ replicates whose sum statistic is more extreme than the observed value. **Linkage disequilibrium** (LD) is the correlation between the genotypes at different SNPs.

**Definition.** For a gene set of $J$ SNPs, $\sum_j W_{F,j}$ is referred to its phenotype-permutation distribution, which accounts for linkage disequilibrium.

## Depends on

- [Chi-square law of the JLS-Fisher statistic](chi-square-law-of-the-jls-fisher-statistic.md)

## Proof depends on

None.

## Sources

- D. Soave, H. Corvol, N. Panjwani, J. Gong, W. Li, P.-Y. Boëlle, P. R. Durie, A. D. Paterson, J. M. Rommens, L. J. Strug, L. Sun, "A joint location-scale test improves power to detect associated SNPs, gene sets, and pathways", American Journal of Human Genetics 97(1) (2015) 125–138, Material and Methods, Joint Location-Scale Testing Procedure for Gene-Set Analysis, <https://doi.org/10.1016/j.ajhg.2015.05.015>, PMCID PMC4572492.
