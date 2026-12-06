# Genotype-dependent trait variance from unmodelled interaction

**Model.** Let $G \in \{0,1,2\}$ be the minor-allele count at a SNP, $E$ an exposure (environmental or genetic background) with $E$ independent of $G$ and $\operatorname{Var}(E) = 1$, and let the quantitative trait follow

$$Y = \beta_0 + \beta_G G + \beta_E E + \beta_{GE}\,GE + \varepsilon, \qquad \varepsilon \sim N(0,1) \text{ independent of } (G,E).$$

**Proposition.** If $E$ is not measured and $Y$ is analysed against $G$ alone, then

$$\sigma_g^2 = \operatorname{Var}(Y \mid G = g) = (\beta_E + \beta_{GE}\,g)^2 + 1, \qquad g = 0,1,2.$$

Hence the genotype-specific variances are unequal whenever $\beta_{GE} \ne 0$, even if $\beta_G = 0$, and the working model $Y = \beta_0 + \beta_G G + \varepsilon_G$ is heteroscedastic.

## Remarks

**The source's version.** Soave et al. write: "Let $Y$ be a quantitative trait and $G$ be the minor allele count for the SNP under investigation ($G$ = 0, 1, or 2); the additive assumption is not critical to the method development. Let $E$ be an exposure variable interacting with the genetic factor. This exposure $E$ could reflect continuous or categorical measures of environmental or genetic background. The underlying true genetic model can include main effects of both $G$ ($\beta_G$) and $E$ ($\beta_E$) on $Y$, as well as the interaction effect ($\beta_{GE}$):" $Y\sim\beta_0+\beta_GG+\beta_EE+\beta_{GE}GE+\varepsilon$ (Equation 1). "We assume that the trait $Y$ is normally distributed with unit variance conditional upon $G$ and $E$, in other words, $\mathrm{Var}(Y\mid G=g, E=e) = 1$ and $\varepsilon\sim N(0,1)$. When considering only $G$, the working model would reduce to" $Y\sim\beta_0+\beta_GG+\varepsilon_G$ (Equation 2). "Pare et al. showed that the conditional variance of $Y$ conditional on $G$ alone could be expressed as $\sigma_G^2 = \mathrm{Var}(Y\mid G = g) = (\beta_E+\beta_{GE}g)^2+1$." (Material and Methods, "Genetic Model and Notation").

Paré et al. derive the formula assuming "that there is an additive interaction between G and a covariate C (with mean equal to zero, variance equal to one, and uncorrelated to G)", and "It is assumed the outcome is standardized so it has unit variance conditional on G and C, that is, the error term $\varepsilon_i\sim N(0,1)$." (Results, "Variance of a quantitative trait by genotype in the presence of an interaction effect").

Soave et al. state the formula without a condition on $E$; the statement above assumes $E$ independent of $G$ with $\operatorname{Var}(E) = 1$.

## Expansion

Conditionally on $G = g$, $Y - \beta_0 - \beta_G g = (\beta_E + \beta_{GE}g)E + \varepsilon$, a sum of independent terms with variances $(\beta_E+\beta_{GE}g)^2\operatorname{Var}(E)$ and $1$. A variance difference across genotypes is therefore a footprint of interaction with an unobserved factor, which motivates scale tests (Levene's test across genotype groups) as a screen for interacting loci, and joint location-scale tests that keep power when the main effect is small.

Statement prerequisites:

Its statement uses only the notions recalled above.

Proof prerequisites:

Its proof consists of the steps listed under Expansion.

## Sources

- D. Soave, H. Corvol, N. Panjwani, J. Gong, W. Li, P.-Y. Boëlle, P. R. Durie, A. D. Paterson, J. M. Rommens, L. J. Strug, L. Sun, "A joint location-scale test improves power to detect associated SNPs, gene sets, and pathways", American Journal of Human Genetics 97(1) (2015) 125–138, Material and Methods ("Genetic Model and Notation", Equations 1–2), <https://doi.org/10.1016/j.ajhg.2015.05.015>, PMCID PMC4572492.
- G. Paré, N. R. Cook, P. M. Ridker, D. I. Chasman, "On the use of variance per genotype as a tool to identify quantitative trait interaction effects: a report from the Women's Genome Health Study", PLoS Genetics 6(6) (2010) e1000981, Results ("Variance of a quantitative trait by genotype in the presence of an interaction effect"), <https://doi.org/10.1371/journal.pgen.1000981>, PMCID PMC2887471.
