# RDR variance decomposition of a phenotype

This page asks how the variance of a quantitative phenotype splits when the effects of an individual's own genome are separated from the effects of its parents' genomes, in a population whose members have both parents genotyped. It fixes the variance components and the direct heritability that relatedness disequilibrium regression (RDR) estimates.

Let $Y$ be a quantitative phenotype in a population whose members have both parents genotyped. Assume direct genetic effects are additive and there is no gene-by-environment interaction. Call the effect of an individual's own genome on its own phenotype **direct**, and the effect of relatives' genomes (for example parental genetic nurture) **indirect**; indirect effects are part of the environment of the proband (the phenotyped individual).

Write $Y = D + E + \epsilon$, with $D$ the direct genetic component, $E$ the environmental component correlated with parental genotype (including parental genetic nurture), and $\epsilon$ the component uncorrelated with both proband and parental genotypes. Let $v_g = \operatorname{Var}(D)$ be the variance explained by direct genetic effects, $h^2 = v_g / \operatorname{Var}(Y)$ the (direct) heritability, $v_{e\sim g} = \operatorname{Var}(E)$, and $c_{g,e} = 2\operatorname{Cov}(D, E)$ twice the covariance between the direct genetic component and the environmental component correlated with parental genotype.

Young et al. call $c_{g,e}$ the covariance between direct genetic and environmental effects; this page defines it as twice that covariance, since $\operatorname{Var}(D + E + \epsilon) = \operatorname{Var} D + \operatorname{Var} E + 2\operatorname{Cov}(D, E) + \operatorname{Var}\epsilon$.

**Proposition.** Under these assumptions,

$$\operatorname{Var}(Y) = v_g + v_{e\sim g} + c_{g,e} + \operatorname{Var}(\epsilon).$$

## Depends on

None.

## Proof depends on

None.

## Sources

- A. I. Young, M. L. Frigge, D. F. Gudbjartsson, et al., "Relatedness disequilibrium regression estimates heritability without environmental bias", *Nature Genetics* (2018), <https://doi.org/10.1038/s41588-018-0178-9> (PMC6130754; Equation (1), section "Defining heritability through random segregation").
