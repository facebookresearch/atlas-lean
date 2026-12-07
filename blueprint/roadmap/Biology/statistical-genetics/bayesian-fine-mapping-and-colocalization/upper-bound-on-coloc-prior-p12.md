# Upper bound on coloc prior p12

In the single-causal-variant colocalization model for two traits, the marginal priors of causality for each trait constrain the per-SNP prior of joint causality. This page asks for the upper limit that the marginal priors place on that joint prior.

In the single-causal-variant colocalization model for two traits, the per-SNP prior probabilities are $p_1$ (causal for trait 1 only), $p_2$ (trait 2 only) and $p_{12}$ (both traits). Write the marginal probabilities that a SNP is causal for each trait as

$$q_1 = p_1 + p_{12}, \qquad q_2 = p_2 + p_{12}.$$

**Lemma.** If $p_1 > 0$ and $p_2 > 0$, then $p_{12} < \min\{q_1, q_2\}$.

## Depends on

- [Colocalization prior parameters](coloc-prior.md)

## Proof depends on

None.

## Expansion

The upper bound states that joint causality cannot be more likely than causality for either trait alone.

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; section "Prior probability of joint or conditional causality").
