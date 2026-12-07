# Consistency of the RDR heritability estimate

This page asks when the heritability estimate from relatedness disequilibrium regression (RDR) is free of environmental bias, in particular when the residual covariance is not of the simple form that RDR assumes when it fits its covariance model.

Let $Y$ be a quantitative phenotype in a population whose members have both parents genotyped. Assume direct genetic effects are additive and there is no gene-by-environment interaction. Call the effect of an individual's own genome on its own phenotype **direct**, and the effect of relatives' genomes (for example parental genetic nurture) **indirect**; indirect effects are part of the environment of the proband (the phenotyped individual). Let $v_g$ be the variance explained by direct genetic effects and $h^2 = v_g / \operatorname{Var}(Y)$ the (direct) heritability, as in [RDR variance decomposition of a phenotype](rdr-variance-decomposition-of-a-phenotype.md).

RDR fits the [RDR covariance model](rdr-covariance-model.md) $\operatorname{Cov}(\mathbf Y) = v_g R + v_{e\sim g} R_{\mathrm{par}} + c_{g,e} R_{o,\mathrm{par}} + \operatorname{Cov}(\epsilon)$ for a vector $\mathbf Y$ of phenotypes, with the working assumption $\operatorname{Cov}(\epsilon) = \sigma^2 I$, where $\sigma^2$ is a residual variance and $I$ the identity matrix; the RDR estimate of $h^2$ is the one this fit gives. Here $v_{e\sim g}$ is the variance of the environmental component correlated with parental genotype, $c_{g,e}$ twice its covariance with the direct genetic component, $\epsilon$ the component uncorrelated with both proband and parental genotypes, $[R]_{ij}$ the realized (identity-by-descent) relatedness of $i$ and $j$, $[R_{\mathrm{par}}]_{ij}$ the relatedness of the parents of $i$ with the parents of $j$, and $[R_{o,\mathrm{par}}]_{ij}$ the relatedness of each of $i, j$ with the parents of the other.

The relatedness disequilibrium of a pair is the deviation $[R]_{ij} - \tfrac12 [R_{\mathrm{par}}]_{ij}$, produced by random segregation in the parents ([Expected relatedness given parental relatedness](expected-relatedness-given-parental-relatedness.md)). Two individuals have indirect genetic effects on each other when the genome of one affects the phenotype of the other; an ancestor-descendant pair is one in which one is a direct ancestor of the other.

**Theorem.** Because relatedness disequilibrium is independent of shared environment apart from indirect genetic effects between the pair, the RDR estimate of $h^2$ converges to the true direct heritability when the sample excludes pairs with indirect genetic effects on each other and ancestor-descendant pairs, even if $\operatorname{Cov}(\epsilon) \ne \sigma^2 I$.

## Depends on

- [RDR variance decomposition of a phenotype](rdr-variance-decomposition-of-a-phenotype.md)
- [RDR covariance model](rdr-covariance-model.md)
- [Expected relatedness given parental relatedness](expected-relatedness-given-parental-relatedness.md)

## Proof depends on

- [RDR covariance model](rdr-covariance-model.md)
- [Expected relatedness given parental relatedness](expected-relatedness-given-parental-relatedness.md)

## Expansion

Fitting $R$ jointly with $R_{\mathrm{par}}$ means $v_g$ is identified only from the segregation-driven deviation of $R$ around $R_{\mathrm{par}}/2$, which family environment, regional stratification and parental nurture cannot mimic. In an Icelandic sample of 54,888 probands with both parents genotyped, RDR gave height $h^2 = 55.4\%$ (s.e. $4.4\%$) and educational attainment $17.0\%$ (s.e. $9.4\%$).

## Sources

- A. I. Young, M. L. Frigge, D. F. Gudbjartsson, et al., "Relatedness disequilibrium regression estimates heritability without environmental bias", *Nature Genetics* (2018), <https://doi.org/10.1038/s41588-018-0178-9> (PMC6130754; section "Environmental bias properties of RDR").
