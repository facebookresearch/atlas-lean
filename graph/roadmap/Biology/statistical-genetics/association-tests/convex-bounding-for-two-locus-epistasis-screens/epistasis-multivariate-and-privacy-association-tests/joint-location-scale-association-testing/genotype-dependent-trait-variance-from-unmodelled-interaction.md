# Genotype-dependent trait variance from unmodelled interaction

**Model.** Let $G \in \{0,1,2\}$ be the minor-allele count at a SNP, with $\Pr(G = g) > 0$ for $g = 0, 1, 2$, $E$ an exposure (environmental or genetic background) with $E$ independent of $G$ and $\operatorname{Var}(E) = 1$, and let the quantitative trait follow

$$Y = \beta_0 + \beta_G G + \beta_E E + \beta_{GE}\,GE + \varepsilon, \qquad \varepsilon \sim N(0,1) \text{ independent of } (G,E).$$

**Proposition.** If $E$ is not measured and $Y$ is analysed against $G$ alone, then

$$\sigma_g^2 = \operatorname{Var}(Y \mid G = g) = (\beta_E + \beta_{GE}\,g)^2 + 1, \qquad g = 0,1,2.$$

Hence the genotype-specific variances are not all equal whenever $\beta_{GE} \ne 0$, even if $\beta_G = 0$, and the working model $Y = \beta_0 + \beta_G G + \varepsilon_G$ is heteroscedastic.

## Remarks

**The source's claims beyond the statement above.** Soave et al. take a quantitative trait $Y$ and the minor allele count $G$ of the SNP being studied ($G$ = 0, 1, or 2), noting that the method does not depend crucially on additivity, and an exposure $E$ that interacts with $G$ and may describe the environment or the genetic background on a continuous or a categorical scale. The true genetic model may contain main effects on $Y$ of $G$ ($\beta_G$) and of $E$ ($\beta_E$) and the effect of their interaction ($\beta_{GE}$): $Y\sim\beta_0+\beta_GG+\beta_EE+\beta_{GE}GE+\varepsilon$ (Equation 1). They assume $Y$ normal with unit variance given $G$ and $E$, that is $\mathrm{Var}(Y\mid G=g, E=e) = 1$ and $\varepsilon\sim N(0,1)$; with $G$ alone the working model becomes $Y\sim\beta_0+\beta_GG+\varepsilon_G$ (Equation 2). They cite Paré et al. as showing that the variance of $Y$ given $G$ alone can be written $\sigma_G^2 = \mathrm{Var}(Y\mid G = g) = (\beta_E+\beta_{GE}g)^2+1$ (Material and Methods, "Genetic Model and Notation").

Paré et al. derive the formula assuming an additive G-by-C interaction, C being a covariate of mean zero and variance one that is uncorrelated with G, and an outcome standardized to unit variance given G and C, so that the error term is $\varepsilon_i\sim N(0,1)$ (Methods, "Variance of a quantitative trait by genotype in the presence of an interaction effect", p. 2).

Soave et al. state the formula without a condition on $E$; the statement above assumes $E$ independent of $G$ with $\operatorname{Var}(E) = 1$.

Soave et al. motivate their joint test: at a biallelic SNP, a GxG or GxE interaction acting on a quantitative phenotype makes the phenotype's distribution differ across the SNP's three genotypes, and so makes its variance (scale) differ; Levene's scale test of equality of variance has been put forward to prioritize SNPs for later GxG and GxE studies; and their joint location-scale test finds association when genetic main effects, interaction effects or both are present, *without* the interactors being specified (Introduction).

## Sources

- D. Soave, H. Corvol, N. Panjwani, J. Gong, W. Li, P.-Y. Boëlle, P. R. Durie, A. D. Paterson, J. M. Rommens, L. J. Strug, L. Sun, "A joint location-scale test improves power to detect associated SNPs, gene sets, and pathways", American Journal of Human Genetics 97(1) (2015) 125–138, Material and Methods ("Genetic Model and Notation", Equations 1–2), <https://doi.org/10.1016/j.ajhg.2015.05.015>, PMCID PMC4572492.
- G. Paré, N. R. Cook, P. M. Ridker, D. I. Chasman, "On the use of variance per genotype as a tool to identify quantitative trait interaction effects: a report from the Women's Genome Health Study", PLoS Genetics 6(6) (2010) e1000981, Methods ("Variance of a quantitative trait by genotype in the presence of an interaction effect"), p. 2, <https://doi.org/10.1371/journal.pgen.1000981>, PMCID PMC2887471.
