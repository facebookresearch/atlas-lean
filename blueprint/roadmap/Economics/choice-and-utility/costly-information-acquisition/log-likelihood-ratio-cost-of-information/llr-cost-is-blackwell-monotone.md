# LLR costs are monotone in the Blackwell order

If experiments $\mu, \nu$ in the class $\mathcal E$ of [the LLR cost page](llr-cost-characterization.md) are such that $\mu$ dominates $\nu$ in the Blackwell order, then $C(\mu) \ge C(\nu)$ for every LLR cost $C$, that is, every cost of the form

$$C(\mu) = \sum_{i \ne j} \beta_{ij} D_{\mathrm{KL}}(\mu_i \,\|\, \mu_j)$$

with $\beta_{ij} \ge 0$.

## Depends on

- [Characterization of log-likelihood-ratio information costs](llr-cost-characterization.md)

## Proof depends on

- [The Kullback–Leibler divergence does not increase under a measurable map](../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md)

## Sources

- L. Pomatto, P. Strack and O. Tamuz, "The cost of information: the case of constant marginal costs", *American Economic Review* 113(5) (2023), 1360–1393, <https://doi.org/10.1257/aer.20190185>, Section II, Proposition 1; online appendix, proof of Proposition 1.
