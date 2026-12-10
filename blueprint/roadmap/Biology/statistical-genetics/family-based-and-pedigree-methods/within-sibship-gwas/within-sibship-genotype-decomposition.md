# Within-sibship genotype decomposition and the population and within-sibship GWAS models

Let sibship $i$ contain $n_i \ge 2$ full siblings with genotypes $G_{ij}$ at a genetic variant, $j = 1, \dots, n_i$, and phenotypes $X_{ij}$. The page assumes genotypes coded as allele counts, $G_{ij}\in\{0,1,2\}$. Decompose each genotype into the **sibship mean** and the **within-sibship deviation**

$$G^F_i = \frac{1}{n_i} \sum_{j=1}^{n_i} G_{ij}, \qquad G^C_{ij} = G_{ij} - G^F_i .$$

The **population model** regresses $X_{ij}$ on $G_{ij}$ and covariates (age, sex, principal components); the **within-sibship model** regresses $X_{ij}$ on $G^C_{ij}$ and $G^F_i$ jointly with the same covariates, and its coefficient $\beta_W$ on $G^C_{ij}$ is the within-sibship estimate.

## Depends on

None.

## Proof depends on

None.

## Remarks

**The source's version.** Howe et al. (2022), Methods ("GWAS analyses"): "Analyses were restricted to include individuals in a sibship, that is, a group of two or more full siblings in the study." The same section: "The within-sibship model is an extension of the population model including the mean sibship genotype (the mean genotype of siblings in each sibship) as a covariate to account for family structure, with each individual’s genotype centered around the mean sibship genotype", and "Age, sex and up to 20 principal components (10 principal components were included in smaller studies at the discretion of study co-authors) were included as covariates in both models. The pipeline used imputed ‘best guess’ genotype calls rather than dosage data."

Howe et al. (2022), Fig. 2 legend: "If parental genotypes are known, $G$ can be separated into nonrandom (determined by parental genotypes) and random (relating to segregation at meiosis) components. Within-sibship GWAS include the mean genotype across a sibship ($G^F$) … as a covariate to capture associations between $G$ and $X$ relating to parents. The within-sibship estimate is defined as the effect of the random component: that is, the association between family-mean-centered genotype $G^C$ (that is, $G - G^F$) and $X$. Demography and indirect genetic effects of parents ($N$) will be captured by $G^F$. The association between $G^C$ and $X$ will not be influenced by these sources of association but could be affected by indirect effects of the siblings themselves, which are not controlled for."

Howe et al. (2022), Methods ("GWAS analyses"): "Standard errors from both estimators were clustered over families at the sibling level to account for nonrandom clustering of siblings within families. Note that this clustering accounts for sibling relationships but does not account for further relatedness present in each sample. … We performed simulations, described below, confirming that such relatedness can lead to underestimating standard errors in the population model and has no effect on the standard errors of the within-sibship model."

Howe et al. (2022), abstract: "We combined data from 178,086 siblings from 19 cohorts to generate population (between-family) and within-sibship (within-family) GWAS estimates for 25 phenotypes. Within-sibship GWAS estimates were smaller than population estimates for height, educational attainment, age at first birth, number of children, cognitive ability, depressive symptoms and smoking."

## Related topics

- [Family Mean](family-mean.md)
- [Within Deviation](within-deviation.md)
- [Population Loss](population-loss.md)
- [Within Loss](within-loss.md)

## Sources

- L. J. Howe, M. G. Nivard, T. T. Morris, et al., *Within-sibship genome-wide association analyses decrease bias in estimates of direct genetic effects*, Nat. Genet. (2022). <https://doi.org/10.1038/s41588-022-01062-7> (PMCID: PMC9110300); read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC9110300/>: abstract, Fig. 2 legend and Methods ("GWAS analyses").
