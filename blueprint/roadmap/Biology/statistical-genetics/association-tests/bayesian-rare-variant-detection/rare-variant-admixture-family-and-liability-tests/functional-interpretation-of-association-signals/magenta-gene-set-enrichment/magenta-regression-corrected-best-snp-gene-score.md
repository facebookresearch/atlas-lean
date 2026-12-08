# MAGENTA regression-corrected best-SNP gene score

This page describes how MAGENTA turns the SNP association p-values near a gene into one gene score. It also describes how MAGENTA corrects that score for gene properties, such as gene size and SNP density, when only genome-wide summary statistics and no genotypes are available.

Let gene $g$ be assigned the set $I(g)$ of SNPs lying within extended gene boundaries (in MAGENTA, 110 kb upstream of the most extreme transcription start and 40 kb downstream of the most extreme transcription end), and let $p_i$ be the association p-value of SNP $i$ from a genome-wide association study or meta-analysis. The best-SNP gene score is $p_g^{\min} = \min_{i \in I(g)} p_i$. This score is stochastically smaller for genes with more SNPs or more independent LD units. The gene properties $v_{g1}, \dots, v_{gq}$ of gene $g$, indexed by $r = 1, \dots, q$, are physical gene size, number of SNPs per kilobase, number of independent SNPs, number of recombination hotspots, genetic distance, and LD-unit distance normalized to the extended gene length. The $\beta_r$ are the regression coefficients of these properties, and the $\hat\beta_r$ are their values estimated by the regression over all genes.

**Definition.** The best-SNP gene score $p_g^{\min}$ is converted to a z-score $z_g$ through the standard normal quantile function. MAGENTA regresses $z_g$ across all genes on gene properties $v_{g1}, \dots, v_{gq}$ by step-wise multiple linear regression, $z_g = \sum_{r} \beta_r v_{gr} + \varepsilon_g$, with no intercept, and uses the residual $\varepsilon_g = z_g - \sum_r \hat\beta_r v_{gr}$ (Equation (3)) as the corrected gene score, with a corrected gene p-value read from the standard normal distribution.

## Expansion

The regression approach estimates the dependence of the best-SNP score on gene properties empirically from the genome-wide data, without genotypes, and Segrè et al. selected the predictors by applying it to 1,000 phenotype permutations of a genome-wide association study, in which every property except genetic distance was significant in roughly half or all of the permutations, so the other five were retained. The best-SNP score is most powerful for genes with one main associated haplotype.

## Sources

- A. V. Segrè, DIAGRAM Consortium, MAGIC investigators, L. Groop, V. K. Mootha, M. J. Daly, D. Altshuler, "Common inherited variation in mitochondrial genes is not enriched for associations with type 2 diabetes or related glycemic traits", PLoS Genetics 6 (2010), e1001058, <https://doi.org/10.1371/journal.pgen.1001058> (PMC2920848), Materials and Methods, MAGENTA Step 2 (Equation 1) and Step 3 (Equations 2–3).
