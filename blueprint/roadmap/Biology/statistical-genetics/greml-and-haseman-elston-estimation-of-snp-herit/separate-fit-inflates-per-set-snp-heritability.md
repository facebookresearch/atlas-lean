# Separate fit inflates per-set SNP heritability

This page compares two ways to estimate the share of phenotypic variance that one set of SNPs explains in a partitioned GREML analysis. One way fits all sets together, and the other fits one set at a time. The question is how the two estimates differ when SNPs in different sets are correlated.

Let $y$ be the vector of phenotypes, $\beta$ the vector of fixed effects, $X$ the incidence matrix of $\beta$, and $I$ the identity matrix. Partition the SNPs into $K$ disjoint sets, and let $A_c$ be the [genetic relationship matrix](grm.md) computed from the SNPs of set $c$. Let $g_c$ be the vector of genetic effects attributable to set $c$, with $\operatorname{var}(g_c) = A_c \sigma_c^2$, and let $\varepsilon$ be the vector of residuals, with $\operatorname{var}(\varepsilon) = I \sigma_e^2$. Here $\sigma_c^2$ is the variance component of set $c$ and $\sigma_e^2$ is the residual variance. The joint fit is the model $y = X\beta + \sum_{c=1}^{K} g_c + \varepsilon$, with all variance components estimated together by REML. The proportion of phenotypic variance explained by set $c$ is $h_c^2 = \sigma_c^2 / \sigma_P^2$, where $\sigma_P^2$ is the phenotypic variance.

**Proposition.** In the joint fit each $h_c^2$ is conditional on the other sets; fitting one set at a time (the separate analysis, $y = X\beta + g_c + \varepsilon$) inflates $h_c^2$ when SNPs in different sets are correlated, for example through population structure.

## Depends on

- [Genetic relationship matrix](grm.md)
- [GREML covariance matrix](greml-cov.md)
- [Partitioned GREML covariance and joint REML](partitioned-greml-covariance-and-joint-reml.md)

## Proof depends on

- [Partitioned GREML covariance and joint REML](partitioned-greml-covariance-and-joint-reml.md)

## Sources

- J. Yang et al., *Genome partitioning of genetic variation for complex traits using common SNPs*, Nat. Genet. 43 (2011), 519–525. <https://doi.org/10.1038/ng.823> (PMCID: PMC4295936) Online Methods, Statistical analysis (separate analysis); Results, section Variance attributed to population structure.
