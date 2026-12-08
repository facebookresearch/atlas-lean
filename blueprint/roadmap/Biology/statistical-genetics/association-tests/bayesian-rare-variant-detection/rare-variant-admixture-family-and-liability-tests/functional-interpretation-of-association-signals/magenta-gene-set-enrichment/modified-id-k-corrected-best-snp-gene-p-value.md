# Modified Šidák-corrected best-SNP gene p-value

This page describes a variant of Šidák's correction of a gene's best-SNP p-value that allows for linkage disequilibrium between the SNPs of a gene region. The MAGENTA authors compare it with their regression-based correction of the best-SNP gene score.

Let gene $g$ be assigned the set $I(g)$ of SNPs lying within extended gene boundaries, and let $p_i$ be the association p-value of SNP $i$ from a genome-wide association study or meta-analysis. The best-SNP gene score is $p_g^{\min} = \min_{i \in I(g)} p_i$. The number $N_g = |I(g)|$ is the number of SNPs with association statistics in the region of gene $g$. Šidák's correction of $p_g^{\min}$ for these $N_g$ SNP tests is $1 - (1 - p_g^{\min})^{N_g}$, as on [Best-SNP gene p-value with Šidák correction](best-snp-gene-p-value-with-id-k-correction.md).

**Definition.** An analytical alternative to Šidák's correction for the $N_g$ SNP tests of gene $g$ is the modification $1 - (1 - p_g^{\min})^{(N_g + 1)/2}$, which assumes that about half of the SNPs in a region are in tight linkage disequilibrium.

## Expansion

Linkage disequilibrium makes the effective number of tests smaller than $N_g$, and Šidák's correction is then conservative, which motivates the $(N_g+1)/2$ heuristic.

## Sources

- A. V. Segrè, DIAGRAM Consortium, MAGIC investigators, L. Groop, V. K. Mootha, M. J. Daly, D. Altshuler, "Common inherited variation in mitochondrial genes is not enriched for associations with type 2 diabetes or related glycemic traits", PLoS Genetics 6 (2010), e1001058, <https://doi.org/10.1371/journal.pgen.1001058> (PMC2920848), Materials and Methods, MAGENTA Step 3 (Equation 5).
