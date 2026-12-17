# Within-sibship genotype decomposition and direct genetic effects

Let sibship $i$ contain $n_i \ge 2$ full siblings with genotypes $G_{ij} \in \{0, 1, 2\}$ at an autosomal variant, $j = 1, \dots, n_i$, and phenotypes $X_{ij}$. Decompose each genotype into the **sibship mean** and the **within-sibship deviation**

$$G^F_i = \frac{1}{n_i} \sum_{j=1}^{n_i} G_{ij}, \qquad G^C_{ij} = G_{ij} - G^F_i .$$

The **population model** regresses $X_{ij}$ on $G_{ij}$ and covariates (age, sex, principal components); the **within-sibship model** regresses $X_{ij}$ on $G^C_{ij}$ and $G^F_i$ jointly with the same covariates, and its coefficient $\beta_W$ on $G^C_{ij}$ is the within-sibship estimate. The page assumes that the covariates and the residual errors are uncorrelated with the pooled within-sibship deviation and have finite second moments.

## Remarks

**The source's claims beyond the statement above.** The source's Fig. 2 legend: $G^F$ picks up demography and the parents' indirect genetic effects ($N$), while the association of $G^C$ with $X$ escapes both of these influences but may still reflect the siblings' own indirect effects, for which nothing controls. Its Methods ("GWAS analyses") go on, after their sentence on clustering (below): this clustering allows for the relationships between siblings but not for any further relatedness within each sample, and simulations that the source describes later confirm that relatedness of this kind can make the population model's standard errors too small while leaving those of the within-sibship model unchanged. Its abstract reports that 19 cohorts with 178,086 siblings in all gave, for 25 phenotypes, GWAS estimates of two kinds, within-sibship (within-family) and population (between-family), and that for smoking, cognitive ability, height, depressive symptoms, educational attainment, number of children and age at first birth the within-sibship estimates came out smaller than the population ones.

## Expansion

The source's Fig. 2 legend describes the design: when the genotypes of the parents are available, $G$ splits into a nonrandom component, fixed by the parental genotypes, and a random one, due to meiotic segregation; within-sibship GWAS take the sibship's mean genotype ($G^F$) as a covariate, which picks up the associations of $G$ with $X$ that come from the parents. On standard errors its Methods ("GWAS analyses") state that, for both estimators, they were computed with clustering by family at the level of siblings, to allow for siblings clustering nonrandomly within families.

## Sources

- L. J. Howe, M. G. Nivard, T. T. Morris, et al., *Within-sibship genome-wide association analyses decrease bias in estimates of direct genetic effects*, Nat. Genet. (2022). <https://doi.org/10.1038/s41588-022-01062-7> (PMCID: PMC9110300)
