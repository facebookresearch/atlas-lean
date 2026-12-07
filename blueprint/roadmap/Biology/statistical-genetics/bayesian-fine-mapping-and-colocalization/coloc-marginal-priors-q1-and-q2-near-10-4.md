# Coloc marginal priors q1 and q2 near 10^-4

Which values should the marginal per-SNP probabilities that a SNP is causal for each trait take in colocalization analysis? This page records what eQTL data, GWAS data and the genome-wide significance threshold suggest for common SNPs.

In the single-causal-variant colocalization model for two traits, the per-SNP prior probabilities are $p_1$ (causal for trait 1 only), $p_2$ (trait 2 only) and $p_{12}$ (both traits). Write the marginal probabilities that a SNP is causal for each trait as

$$q_1 = p_1 + p_{12}, \qquad q_2 = p_2 + p_{12}.$$

From GTEx eQTL data, a marginal probability is estimated as the number of LD-independent significant eQTL variants divided by the number of SNPs tested in a window around a gene. From the GWAS Catalog, it is estimated as the number of hits per study divided by the number of common SNPs (about 2,000,000). Here $p$ is the association p-value of a SNP, and $p < 5 \times 10^{-8}$ is the conventional genome-wide significance threshold. The posterior obtained at this threshold is the posterior probability of association at a SNP that reaches it, computed with a given marginal prior.

**Proposition.** Empirical estimates from GTEx eQTL data and the GWAS Catalog, and the posterior obtained at $p < 5 \times 10^{-8}$, all support $q_1, q_2 \approx 10^{-4}$ for common SNPs.

## Depends on

- [Colocalization prior parameters](coloc-prior.md)

## Proof depends on

- [Colocalization prior parameters](coloc-prior.md)

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; section "Marginal priors", Fig 3).
