# Within-sibship genotype decomposition and direct genetic effects

Let sibship $i$ contain $n_i \ge 2$ full siblings with genotypes $G_{ij} \in \{0, 1, 2\}$ at an autosomal variant, $j = 1, \dots, n_i$, and phenotypes $X_{ij}$. Decompose each genotype into the **sibship mean** and the **within-sibship deviation**

$$G^F_i = \frac{1}{n_i} \sum_{j=1}^{n_i} G_{ij}, \qquad G^C_{ij} = G_{ij} - G^F_i .$$

The **population model** regresses $X_{ij}$ on $G_{ij}$ and covariates (age, sex, principal components); the **within-sibship model** regresses $X_{ij}$ on $G^C_{ij}$ and $G^F_i$ jointly with the same covariates, and its coefficient $\beta_W$ on $G^C_{ij}$ is the within-sibship estimate.

**Properties.**

1. $\sum_{j} G^C_{ij} = 0$ in every sibship, so $G^C$ is orthogonal to every variable that is constant within sibships. By the Frisch–Waugh–Lovell theorem, without further covariates the least-squares estimate is the fixed-effects (sibling-difference) estimator

$$\hat\beta_W = \frac{\sum_{i,j} G^C_{ij} X_{ij}}{\sum_{i,j} (G^C_{ij})^2}.$$

2. Under Mendelian segregation every sibling has $\mathbb E[G_{ij} \mid G_{P,i}, G_{M,i}] = (G_{P,i} + G_{M,i})/2$, so $\mathbb E[G^C_{ij} \mid G_{P,i}, G_{M,i}] = 0$: the deviation reflects only the randomness of meiosis and is uncorrelated with any function of the parental genotypes and with family-level confounders.
3. Consequently $\beta_W$ is free of bias from population stratification, assortative mating and indirect genetic effects of parents, which load on $G^F_i$; it can still absorb indirect genetic effects of the siblings themselves.

## Expansion

The source's Fig. 2 legend describes the design: "If parental genotypes are known, $G$ can be separated into nonrandom (determined by parental genotypes) and random (relating to segregation at meiosis) components. Within-sibship GWAS include the mean genotype across a sibship ($G^F$) … as a covariate to capture associations between $G$ and $X$ relating to parents." On standard errors its Methods ("GWAS analyses") state: "Standard errors from both estimators were clustered over families at the sibling level to account for nonrandom clustering of siblings within families. Note that this clustering accounts for sibling relationships but does not account for further relatedness present in each sample. … We performed simulations, described below, confirming that such relatedness can lead to underestimating standard errors in the population model and has no effect on the standard errors of the within-sibship model." The source's abstract reports: "We combined data from 178,086 siblings from 19 cohorts to generate population (between-family) and within-sibship (within-family) GWAS estimates for 25 phenotypes. Within-sibship GWAS estimates were smaller than population estimates for height, educational attainment, age at first birth, number of children, cognitive ability, depressive symptoms and smoking."

## Sources

- L. J. Howe, M. G. Nivard, T. T. Morris, et al., *Within-sibship genome-wide association analyses decrease bias in estimates of direct genetic effects*, Nat. Genet. (2022). <https://doi.org/10.1038/s41588-022-01062-7> (PMCID: PMC9110300)
