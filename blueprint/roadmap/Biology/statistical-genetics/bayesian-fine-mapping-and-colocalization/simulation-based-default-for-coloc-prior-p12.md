# Simulation-based default for coloc prior p12

The single-causal-variant colocalization model for two traits needs a value for the per-SNP prior of joint causality, and the posterior depends strongly on it. This page asks which value simulated data support as a default for this prior.

In the single-causal-variant colocalization model for two traits, the per-SNP prior probabilities are $p_1$ (causal for trait 1 only), $p_2$ (trait 2 only) and $p_{12}$ (both traits). The regional hypotheses compared here are $H_3$ (association to both traits, distinct causal variants) and $H_4$ (association to both traits, shared causal variant). In the simulations, GWAS data are simulated under each hypothesis over a range of sample sizes, and the average posterior probability of each hypothesis is computed for each value of $p_{12}$. A value of $p_{12}$ favours $H_4$ when $H_3$ is true if data simulated under $H_3$ give posterior support to $H_4$. A value is more robust if this kind of wrong support happens less across the simulated scenarios.

**Proposition.** With $p_1 = p_2 = 10^{-4}$ fixed, simulations indicate $p_{12} = 5 \times 10^{-6}$ is more robust than the older default $10^{-5}$, which can favour $H_4$ when $H_3$ is true.

## Depends on

- [The five colocalization hypotheses](coloc-hypothesis.md)
- [Colocalization prior parameters](coloc-prior.md)

## Proof depends on

None.

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; section "Prior probability of joint or conditional causality").
