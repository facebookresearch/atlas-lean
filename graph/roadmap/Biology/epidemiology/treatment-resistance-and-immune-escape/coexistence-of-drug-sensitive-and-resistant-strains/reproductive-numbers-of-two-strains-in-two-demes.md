# Reproductive numbers of two strains in two demes

This page covers a two-deme version of the partial-treatment model of drug resistance. One deme is always treated and the other never is. The question is what basic reproductive number each strain has, the drug-sensitive one and the drug-resistant one.

Split the population of the [partial-treatment model](competitive-exclusion-under-partial-treatment.md) into two equal demes. Every individual in one deme is treated whenever infected and nobody in the other deme is. Transmission occurs at rate $\kappa$ within a deme and at rate $\beta$ between demes, with $0 \le \beta \le \kappa$. Infected individuals recover and become susceptible again at rate $g$. Here $\epsilon$ is the drug efficacy: transmission of the drug-sensitive strain from a treated individual is multiplied by $1-\epsilon$. The drug-resistant strain pays a cost of resistance $c$, which multiplies its transmission by $1-c$ whether or not the source individual is treated. Let $w_u, r_u$ be the proportions of the untreated deme infected with the sensitive and resistant strains, and $w_t, r_t$ the same for the treated deme. Then

$$\dot w_u = \tfrac12\big(\kappa w_u + \beta (1-\epsilon) w_t\big)(1 - w_u - r_u) - g w_u, \qquad \dot w_t = \tfrac12\big(\beta w_u + \kappa (1-\epsilon) w_t\big)(1 - w_t - r_t) - g w_t,$$

$$\dot r_u = \tfrac12 (1-c)\big(\kappa r_u + \beta r_t\big)(1 - w_u - r_u) - g r_u, \qquad \dot r_t = \tfrac12 (1-c)\big(\beta r_u + \kappa r_t\big)(1 - w_t - r_t) - g r_t.$$

**Theorem.** The next-generation method gives the strain reproductive numbers

$$R_0^{w} = \frac{\kappa (2 - \epsilon) + \sqrt{\kappa^2 \epsilon^2 + 4 (1 - \epsilon) \beta^2}}{4 g}, \qquad R_0^{r} = \frac{(1 - c)(\kappa + \beta)}{2 g}$$

of the sensitive strain ($R_0^w$) and the resistant strain ($R_0^r$).

## Depends on

- [Competitive exclusion of drug-sensitive and resistant strains under partial treatment](competitive-exclusion-under-partial-treatment.md)
- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [The spectrum of a real 2 × 2 matrix is its set of characteristic roots](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/mem-spectrum-iff-is-char-root.md)

## Proof sketch

At the infection-free state, the sensitive strain's next-generation matrix is $\frac{1}{2g}\begin{pmatrix} \kappa & \beta(1-\epsilon) \\ \beta & \kappa(1-\epsilon) \end{pmatrix}$. Its trace is $\kappa(2-\epsilon)/(2g)$ and its determinant is $(1-\epsilon)(\kappa^2 - \beta^2)/(4g^2)$. Its largest eigenvalue is the stated $R_0^w$, because the discriminant simplifies to $\kappa^2 \epsilon^2 + 4(1-\epsilon)\beta^2$. The resistant strain's matrix $\frac{1-c}{2g}\begin{pmatrix} \kappa & \beta \\ \beta & \kappa \end{pmatrix}$ has largest eigenvalue $(1-c)(\kappa+\beta)/(2g)$. For $\epsilon = 0$ the two formulas agree up to the factor $1 - c$. For $\beta = \kappa$ the population is effectively well mixed with $f = 1/2$.

## Sources

- M. S. Krieger, C. E. Denison, T. L. Anderson, M. A. Nowak and A. L. Hill, "Population structure across scales facilitates coexistence and spatial heterogeneity of antibiotic-resistant infections", PLoS Computational Biology 16 (2020) e1008010, Results ("Limited coexistence in two connected subpopulations with heterogeneous treatment distribution") and Methods ("Model equations", Equation 2), <https://doi.org/10.1371/journal.pcbi.1008010>, PMCID: PMC7365476.
