# Best-SNP gene p-value with Šidák correction

This page describes an analytical way to correct a gene's best-SNP p-value for the number of SNPs tested in the gene region. It is the alternative that the MAGENTA authors compare with their regression-based correction of the best-SNP gene score.

Let gene $g$ be assigned the set $I(g)$ of SNPs lying within extended gene boundaries, and let $p_i$ be the association p-value of SNP $i$ from a genome-wide association study or meta-analysis. The best-SNP gene score is $p_g^{\min} = \min_{i \in I(g)} p_i$. The number $N_g = |I(g)|$ is the number of SNPs with association statistics in the region of gene $g$.

**Definition.** The analytical alternative is Šidák's correction for the $N_g = |I(g)|$ SNP tests, which gives the gene p-value $p_g^{\mathrm{Sidak}} = 1 - \big(1 - p_g^{\min}\big)^{N_g}$.

## Expansion

If the $N_g$ SNP p-values were independent and uniform under the null, $\mathbb P(p_g^{\min} \le x) = 1 - (1-x)^{N_g}$, so Šidák's formula gives an exactly uniform gene p-value. Linkage disequilibrium makes the effective number of tests smaller than $N_g$, and the correction is then conservative.

## Sources

- A. V. Segrè, DIAGRAM Consortium, MAGIC investigators, L. Groop, V. K. Mootha, M. J. Daly, D. Altshuler, "Common inherited variation in mitochondrial genes is not enriched for associations with type 2 diabetes or related glycemic traits", PLoS Genetics 6 (2010), e1001058, <https://doi.org/10.1371/journal.pgen.1001058> (PMC2920848), Materials and Methods, MAGENTA Step 3 (Equation 4).
