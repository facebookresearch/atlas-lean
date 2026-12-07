# Functional-fraction bound on coloc prior p12

Not all of the genome is functional, so a SNP that is causal for one trait is more likely than a random SNP to be causal for another. This page asks what lower limit this places on the per-SNP prior of joint causality in the colocalization model.

In the single-causal-variant colocalization model for two traits, the per-SNP prior probabilities are $p_1$ (causal for trait 1 only), $p_2$ (trait 2 only) and $p_{12}$ (both traits). Write the marginal probabilities that a SNP is causal for each trait as

$$q_1 = p_1 + p_{12}, \qquad q_2 = p_2 + p_{12}.$$

A variant is functional when it lies in a part of the genome that has a biological function. Chance co-occurrence is the probability that a SNP is causal for both traits when causality for trait 1 and causality for trait 2 are independent events among functional variants.

**Theorem.** Let $f$ be the proportion of variants that are functional, with $0 < f \le 1$, and assume that every causal variant for either trait is functional. Then a SNP is causal for both traits by chance alone with probability $q_1 q_2/f$. Hence, for traits that share causal variants more often than by chance alone, $q_1 q_2/f < p_{12}$.

## Depends on

- [Colocalization prior parameters](coloc-prior.md)

## Proof depends on

None.

## Expansion

The lower bound $q_1q_2/f$ is the co-occurrence rate of independent traits once causality is known to imply functionality.

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; section "Prior probability of joint or conditional causality"; derivation in S1 Text).
