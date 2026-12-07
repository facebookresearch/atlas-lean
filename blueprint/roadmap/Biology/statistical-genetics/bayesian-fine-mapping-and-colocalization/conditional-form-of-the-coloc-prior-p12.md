# Conditional form of the coloc prior p12

In the single-causal-variant colocalization model for two traits, an investigator may find it easier to judge a conditional chance than a joint one. This page writes the per-SNP prior of joint causality through a conditional probability and a marginal prior.

In the single-causal-variant colocalization model for two traits, the per-SNP prior probabilities are $p_1$ (causal for trait 1 only), $p_2$ (trait 2 only) and $p_{12}$ (both traits). So $p_{12}$ is the prior probability that a SNP is causal for both traits. Write the marginal probability that a SNP is causal for trait 2 as

$$q_2 = p_2 + p_{12}.$$

**Lemma.** Equivalently $p_{12} = q_{1|2}\, q_2$, where $q_{1|2}$ is the probability that a SNP causal for trait 2 is also causal for trait 1.

## Depends on

- [Colocalization prior parameters](coloc-prior.md)

## Proof depends on

None.

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; section "Prior probability of joint or conditional causality").
