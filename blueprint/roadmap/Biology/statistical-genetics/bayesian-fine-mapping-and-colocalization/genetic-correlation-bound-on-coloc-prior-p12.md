# Genetic-correlation bound on coloc prior p12

When two GWAS traits are compared in the single-causal-variant colocalization model, their genetic correlation may be known. This page asks how that correlation limits the per-SNP prior that a SNP is causal for both traits.

In the single-causal-variant colocalization model for two traits, the per-SNP prior probabilities are $p_1$ (causal for trait 1 only), $p_2$ (trait 2 only) and $p_{12}$ (both traits). Write the marginal probabilities that a SNP is causal for each trait as

$$q_1 = p_1 + p_{12}, \qquad q_2 = p_2 + p_{12},$$

and assume $q_1, q_2 > 0$. The genetic correlation $r_g$ of the two traits is the correlation of their genetic effects across the genome. It measures the average proportion of the genetic variance of the two traits that is shared across the genome. Among the causal variants, $n_{12}$ is the number shared by both traits, $n_1$ the number causal for trait 1 only and $n_2$ the number causal for trait 2 only. These counts are taken in proportion to the per-SNP priors, $n_{12} : n_1 : n_2 = p_{12} : p_1 : p_2$. So $n_{12} + n_1$ is proportional to $q_1$ and $n_{12} + n_2$ to $q_2$, and
$$\frac{n_{12}}{\sqrt{(n_{12} + n_1)(n_{12} + n_2)}} = \frac{p_{12}}{\sqrt{q_1 q_2}}.$$

**Theorem.** If shared causal variants do not differ systematically in allele frequency or effect size from non-shared ones, then $|r_g| \le n_{12}/\sqrt{(n_{12} + n_1)(n_{12} + n_2)}$, where $n_{12}, n_1, n_2$ count shared and trait-specific causal variants. Since this ratio equals $p_{12}/\sqrt{q_1 q_2}$, it follows that $|r_g| \sqrt{q_1 q_2} \le p_{12}$.

## Depends on

- [Colocalization prior parameters](coloc-prior.md)

## Proof depends on

None.

## Expansion

The genetic-correlation bound treats $r_g$ as the overlap of the two causal sets, normalized by their sizes, which is proportional to $p_{12}/\sqrt{q_1 q_2}$.

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; section "Prior probability of joint or conditional causality"; derivation in S1 Text).
