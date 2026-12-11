# Stable coexistence of both strains in two demes

This page covers a two-deme model of drug resistance in which one deme is always treated and the other never is. The question is whether drug-sensitive and drug-resistant strains can persist together at a stable equilibrium, both in the whole population and inside each deme.

Split the population of the [partial-treatment model](competitive-exclusion-under-partial-treatment.md) into two equal demes. Every individual in one deme is treated whenever infected and nobody in the other deme is. Transmission occurs at rate $\kappa$ within a deme and at rate $\beta$ between demes, with $0 \le \beta \le \kappa$. Infected individuals recover and become susceptible again at rate $g$. Here $\epsilon$ is the drug efficacy: transmission of the drug-sensitive strain from a treated individual is multiplied by $1-\epsilon$. The drug-resistant strain pays a cost of resistance $c$, which multiplies its transmission by $1-c$. Let $w_u, r_u$ be the proportions of the untreated deme infected with the sensitive and resistant strains, and $w_t, r_t$ the same for the treated deme. Then

$$\dot w_u = \tfrac12\big(\kappa w_u + \beta (1-\epsilon) w_t\big)(1 - w_u - r_u) - g w_u, \qquad \dot w_t = \tfrac12\big(\beta w_u + \kappa (1-\epsilon) w_t\big)(1 - w_t - r_t) - g w_t,$$

$$\dot r_u = \tfrac12 (1-c)\big(\kappa r_u + \beta r_t\big)(1 - w_u - r_u) - g r_u, \qquad \dot r_t = \tfrac12 (1-c)\big(\beta r_u + \kappa r_t\big)(1 - w_t - r_t) - g r_t.$$

The strain reproductive numbers, from [Reproductive numbers of two strains in two demes](reproductive-numbers-of-two-strains-in-two-demes.md), are $R_0^{w} = \big(\kappa (2 - \epsilon) + \sqrt{\kappa^2 \epsilon^2 + 4 (1 - \epsilon) \beta^2}\big)/(4 g)$ for the sensitive strain and $R_0^{r} = (1 - c)(\kappa + \beta)/(2 g)$ for the resistant strain.

**Proposition.** Unlike the well-mixed case, comparing $R_0^w$ with $R_0^r$ no longer determines the outcome. Besides equilibria with only one strain, the system has a stable equilibrium in which both strains coexist, and coexist within each deme.

In numerical exploration with $\epsilon = 0.9$, this occurs only for weak between-deme coupling ($\beta/\kappa < 0.7$) and intermediate costs of resistance $c$.

## Depends on

- [Competitive exclusion of drug-sensitive and resistant strains under partial treatment](competitive-exclusion-under-partial-treatment.md)
- [Reproductive numbers of two strains in two demes](reproductive-numbers-of-two-strains-in-two-demes.md)

## Proof depends on

None.

## Proof sketch

When mixing happens mostly within demes, a strain that is disfavored globally can still be favored locally. The resistant strain is favored in the treated deme and the sensitive strain in the untreated deme. Cross-deme transmission then keeps each strain present in both demes. The paper derives the coexistence boundaries in its supplement. It reports that the region is small, even for this extreme clustering of treatment. The numbers above come from those numerical results.

## Sources

- M. S. Krieger, C. E. Denison, T. L. Anderson, M. A. Nowak and A. L. Hill, "Population structure across scales facilitates coexistence and spatial heterogeneity of antibiotic-resistant infections", PLoS Computational Biology 16 (2020) e1008010, Results ("Limited coexistence in two connected subpopulations with heterogeneous treatment distribution", Figure 3D–G), <https://doi.org/10.1371/journal.pcbi.1008010>, PMCID: PMC7365476.
