# Coloc p12 of 5e-6 more robust than 1e-5

Which value of the per-SNP prior that a SNP is causal for both traits gives robust colocalization inference? This page compares the older coloc default with a smaller value, using simulated data.

In the single-causal-variant colocalization model for two traits, the per-SNP prior probabilities are $p_1$ (causal for trait 1 only), $p_2$ (trait 2 only) and $p_{12}$ (both traits). $H_3$ is the regional hypothesis that both traits are associated through distinct causal variants. $H_4$ is the regional hypothesis that both traits are associated through one shared causal variant. In the simulations, data are generated under each hypothesis and analysed with $p_1 = p_2 = 10^{-4}$ and a range of values of $p_{12}$. A prior favours $H_4$ when the analysis gives posterior support to $H_4$.

**Proposition.** In the colocalization model, simulations indicate $p_{12} = 5 \times 10^{-6}$ is more robust than the older default $10^{-5}$, which can favour $H_4$ when $H_3$ is true.

## Depends on

- [The five colocalization hypotheses](coloc-hypothesis.md)
- [Colocalization prior parameters](coloc-prior.md)

## Proof depends on

- [The five colocalization hypotheses](coloc-hypothesis.md)
- [Colocalization prior parameters](coloc-prior.md)

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; section "Prior probability of joint or conditional causality", Fig 4).
