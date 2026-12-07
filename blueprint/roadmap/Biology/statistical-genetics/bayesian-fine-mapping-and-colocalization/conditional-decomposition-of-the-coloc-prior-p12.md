# Conditional decomposition of the coloc prior p12

When no joint genome-wide data on two traits exist, the per-SNP prior that a SNP is causal for both traits must come from investigator judgement. This page writes that prior through a conditional probability, which can be easier to judge.

In the single-causal-variant colocalization model for two traits, the per-SNP prior probabilities are $p_1$ (causal for trait 1 only), $p_2$ (trait 2 only) and $p_{12}$ (both traits). The marginal probability that a SNP is causal for trait 2 is $q_2 = p_2 + p_{12}$.

**Lemma.** The per-SNP prior $p_{12}$ is the probability that a SNP is causal for both trait 1 and trait 2. Equivalently $p_{12} = q_{1|2}\, q_2$, where $q_{1|2}$ is the probability that a SNP causal for trait 2 is also causal for trait 1.

## Depends on

- [Colocalization prior parameters](coloc-prior.md)

## Proof depends on

- [Colocalization prior parameters](coloc-prior.md)

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; section "Prior probability of joint or conditional causality", conditional probabilities, final approach).
