# Empirical marginal priors for coloc

The single-causal-variant colocalization model for two traits needs a value for the prior probability that a SNP is causal for each trait. This page asks which value existing single-trait association data support for these marginal priors.

In the single-causal-variant colocalization model for two traits, the per-SNP prior probabilities are $p_1$ (causal for trait 1 only), $p_2$ (trait 2 only) and $p_{12}$ (both traits). Write the marginal probabilities that a SNP is causal for each trait as

$$q_1 = p_1 + p_{12}, \qquad q_2 = p_2 + p_{12}.$$

Common SNPs are SNPs with a minor allele frequency above about 5%; there are about 2 million of them. GTEx is the Genotype-Tissue Expression project, and an eQTL is a variant associated with the expression of a gene. The GTEx estimate is the number of independent significant eQTL variants divided by the number of SNPs considered in a window around the gene. The GWAS Catalog estimate is the number of hits of a study divided by the number of common SNPs. $p$ is the association p-value of a SNP, and the posterior obtained at $p < 5 \times 10^{-8}$ is the posterior probability of association of a SNP at this genome-wide significance threshold, computed from a single-SNP Bayes factor and the prior $q_1$ or $q_2$.

**Proposition.** Empirical estimates from GTEx eQTL data and the GWAS Catalog, and the posterior obtained at $p < 5 \times 10^{-8}$, all support $q_1, q_2 \approx 10^{-4}$ for common SNPs.

## Depends on

- [Colocalization prior parameters](coloc-prior.md)

## Proof depends on

None.

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; section "Marginal priors").
