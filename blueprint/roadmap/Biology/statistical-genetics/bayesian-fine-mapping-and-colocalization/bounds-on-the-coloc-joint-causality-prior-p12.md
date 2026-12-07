# Bounds on the coloc joint causality prior p12

Which values of the per-SNP prior that a SNP is causal for both traits agree with the marginal causal probabilities, the functional fraction of the genome and the genetic correlation of the two traits? This page bounds that prior from below and from above.

In the single-causal-variant colocalization model for two traits, the per-SNP prior probabilities are $p_1$ (causal for trait 1 only), $p_2$ (trait 2 only) and $p_{12}$ (both traits). Write the marginal probabilities that a SNP is causal for each trait as

$$q_1 = p_1 + p_{12}, \qquad q_2 = p_2 + p_{12}.$$

The proportion of genetic variants that are functional is $f$. The genetic correlation of the two traits is $r_g$: the proportion of the genetic variance of the two traits that is shared, averaged across the genome. Among the causal variants, $n_{12}$ is the number of variants causal for both traits, $n_1$ is the number of variants causal for trait 1 only, and $n_2$ is the number of variants causal for trait 2 only. These counts are taken over the variants considered, so they are in the ratio $n_{12} : n_1 : n_2 = p_{12} : p_1 : p_2$, and hence $n_{12}/\sqrt{(n_{12}+n_1)(n_{12}+n_2)} = p_{12}/\sqrt{q_1 q_2}$. Two independent traits have causal variants at the same functional variant by chance alone with probability $q_1 q_2/f$.

**Theorem.** Let $f$ be the proportion of variants that are functional and $r_g$ the genetic correlation of the two traits, and let $p_1, p_2 > 0$. If shared causal variants do not differ systematically in allele frequency or effect size from non-shared ones, then $|r_g| \le n_{12}/\sqrt{(n_{12} + n_1)(n_{12} + n_2)} = p_{12}/\sqrt{q_1 q_2}$, where $n_{12}, n_1, n_2$ count shared and trait-specific causal variants, so $|r_g| \sqrt{q_1 q_2} \le p_{12}$. Always $p_{12} < \min\{q_1, q_2\}$. If in addition joint causality is more likely than the chance co-occurrence $q_1 q_2/f$ of causal variants of two independent traits, then $q_1 q_2/f < p_{12}$, and together
$$\max\Bigl\{\frac{q_1 q_2}{f},\ |r_g| \sqrt{q_1 q_2}\Bigr\} \le p_{12} < \min\{q_1, q_2\}.$$

## Depends on

- [Colocalization prior parameters](coloc-prior.md)

## Proof depends on

- [Colocalization prior parameters](coloc-prior.md)

## Expansion

The lower bound $q_1q_2/f$ is the co-occurrence rate of independent traits once causality is known to imply functionality. It is a modelling assumption for elicitation, not a consequence of the assumption on shared variants. The genetic-correlation bound treats $r_g$ as the overlap of the two causal sets, normalized by their sizes, which equals $p_{12}/\sqrt{q_1 q_2}$. This bound can hold with equality, for example for two traits with the same causal variants and effects, so it is stated with $\le$, although the source prints the combined range with strict inequalities. The upper bound states that joint causality cannot be more likely than causality for either trait alone, and it is strict because $p_1, p_2 > 0$.

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; section "Prior probability of joint or conditional causality", bounds on $p_{12}$; derivations in S1 Text).
