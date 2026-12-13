# Log-likelihood-ratio cost of information

On experiments about a finite state space whose state-conditional signal laws are mutually absolutely continuous with log-likelihood ratios of finite moments, the information cost functions that depend only on Blackwell content, add over independent experiments, scale linearly under dilution and are uniformly continuous for some moment-augmented total-variation distance $d_N$ are exactly the nonnegative combinations $\sum_{i \ne j} \beta_{ij} D_{\mathrm{KL}}(\mu_i \,\|\, \mu_j)$ of Kullback–Leibler divergences between the signal distributions in different states.

## Idea

Constant marginal cost of information means two independent samples cost twice one sample and a half-chance of running an experiment costs half as much. These two requirements, with invariance and continuity, force the cost to be linear in the expected log-likelihood ratios. The coefficient $\beta_{ij}$ prices evidence distinguishing state $i$ from state $j$. Experiments that rule out a state with certainty would get infinite cost, which is why they are excluded.

## Statements

- [Characterization of log-likelihood-ratio information costs](llr-cost-characterization.md)
- [LLR costs are monotone in the Blackwell order](llr-cost-is-blackwell-monotone.md)

## In Mathlib

- [Kullback–Leibler divergence between two measures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/KullbackLeibler/Basic.lean#L55 "InformationTheory.klDiv"); for probability measures with $\mu \ll \nu$ and integrable log-likelihood ratio it is the divergence $D_{\mathrm{KL}}(\mu \,\|\, \nu)$ used here, and $\infty$ otherwise.
- [Data processing inequality for a Markov kernel](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/KullbackLeibler/DataProcessing.lean#L184 "InformationTheory.klDiv_comp_right_le"): pushing both measures through the same Markov kernel does not increase the divergence.

## Sources

- L. Pomatto, P. Strack and O. Tamuz, "The cost of information: the case of constant marginal costs", *American Economic Review* 113(5) (2023), 1360–1393, <https://doi.org/10.1257/aer.20190185>.
