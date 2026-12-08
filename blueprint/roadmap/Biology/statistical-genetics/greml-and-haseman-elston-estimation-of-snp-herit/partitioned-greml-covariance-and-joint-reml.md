# Partitioned GREML covariance and joint REML

This page sets up the mixed linear model that splits SNP heritability across several disjoint sets of SNPs, such as chromosomes, genomic segments, or genic and intergenic regions. It also says how the variance components and the per-set variance proportions of that model are defined and estimated.

Let $y$ be the vector of phenotypes, $\beta$ the vector of fixed effects (for example the first 10 principal components), $X$ the incidence matrix of $\beta$, and $I$ the identity matrix. Partition the SNPs into $K$ disjoint sets (chromosomes, genomic segments, or genic and intergenic regions), and let $A_c$ be the [genetic relationship matrix](grm.md) computed from the SNPs of set $c$. Let $g_c$ be the vector of genetic effects attributable to the SNPs of set $c$, and let $\varepsilon$ be the vector of residuals. Let $\sigma_c^2$ be the variance component of set $c$, $\sigma_e^2$ the residual variance, and $\sigma_P^2$ the phenotypic variance.

**Definition.** The partitioned mixed linear model is

$$y = X\beta + \sum_{c=1}^{K} g_c + \varepsilon, \qquad \operatorname{var}(g_c) = A_c \sigma_c^2, \quad \operatorname{var}(\varepsilon) = I \sigma_e^2,$$

with $g_1, \dots, g_K, \varepsilon$ mutually uncorrelated, so that

$$\operatorname{var}(y) = V = \sum_{c=1}^{K} A_c \sigma_c^2 + I \sigma_e^2.$$

The variance components are estimated jointly by REML, and the proportion of phenotypic variance explained by set $c$ is $h_c^2 = \sigma_c^2 / \sigma_P^2$.

## Depends on

- [Genetic relationship matrix](grm.md)
- [GREML covariance matrix](greml-cov.md)

## Proof depends on

None.

## Expansion

If the total genetic value is a sum of independent per-set contributions, each with covariance proportional to its own relationship matrix, then the phenotypic covariance is the stated sum, and the single-component GREML model is the case $K = 1$. The paper uses the decomposition to regress $h_c^2$ on chromosome length and gene content.

## Sources

- J. Yang et al., *Genome partitioning of genetic variation for complex traits using common SNPs*, Nat. Genet. 43 (2011), 519–525. <https://doi.org/10.1038/ng.823> (PMCID: PMC4295936) Online Methods, Statistical analysis (joint analysis of all chromosomes, of genomic segments, and of genic and intergenic regions).
