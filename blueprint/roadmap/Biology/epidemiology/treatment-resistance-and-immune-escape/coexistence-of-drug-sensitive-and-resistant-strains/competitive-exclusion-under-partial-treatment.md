# Competitive exclusion of drug-sensitive and resistant strains under partial treatment

Consider a well-mixed population in which a drug-sensitive (wild-type) and a drug-resistant strain spread by SIS dynamics with no co-infection or super-infection. Infected individuals transmit at rate $\kappa > 0$ and recover to susceptibility at rate $g > 0$. A fraction $f \in [0, 1]$ of individuals is treated whenever infected; treatment multiplies the transmission of the sensitive strain by $1 - \epsilon$ ($0 < \epsilon < 1$) and does not affect the resistant strain, which instead pays a transmission cost $c \in (0, 1)$. With $w_u, w_t, r_u, r_t$ the proportions of the population infected with the sensitive or resistant strain and untreated or treated,

$$\dot w_u = \kappa\big(w_u + (1-\epsilon) w_t\big)\big((1-f) - w_u - r_u\big) - g w_u, \qquad \dot w_t = \kappa\big(w_u + (1-\epsilon) w_t\big)\big(f - w_t - r_t\big) - g w_t,$$

$$\dot r_u = \kappa (1-c)(r_u + r_t)\big((1-f) - w_u - r_u\big) - g r_u, \qquad \dot r_t = \kappa (1-c)(r_u + r_t)\big(f - w_t - r_t\big) - g r_t.$$

The strain-specific basic reproductive numbers are

$$R_0^{w} = \frac{\kappa (1 - \epsilon f)}{g}, \qquad R_0^{r} = \frac{\kappa (1 - c)}{g}.$$

Call a state physical when its four proportions are nonnegative, $w_u + r_u \le 1 - f$ and $w_t + r_t \le f$, and consider the solutions on $[0, \infty)$ that start at a physical state. If $R_0^w < 1$ and $R_0^r < 1$, every such solution tends to the infection-free state, which is then the only physical equilibrium. If $R_0^w > 1$, the sensitive-only state $\big((1-f)(1 - 1/R_0^w), f(1 - 1/R_0^w), 0, 0\big)$, of total prevalence $1 - 1/R_0^w$, is a physical equilibrium; if moreover $R_0^r < R_0^w$, every such solution with $w_u + w_t > 0$ at time $0$ tends to it. Symmetrically, if $R_0^r > 1$, the resistant-only state $\big(0, 0, (1-f)(1 - 1/R_0^r), f(1 - 1/R_0^r)\big)$ is a physical equilibrium; if moreover $R_0^w < R_0^r$, every such solution with $r_u + r_t > 0$ at time $0$ tends to it. Moreover $R_0^w < R_0^r$ if and only if $\epsilon f > c$, and when $R_0^r > 1$ and both strains are present at time $0$, a solution tends to the resistant-only equilibrium if and only if $\epsilon f > c$. No physical equilibrium with both strains present attracts every such solution that starts close enough to it: partial treatment coverage alone never allows stable coexistence in an unstructured population.

## Sources

- M. S. Krieger, C. E. Denison, T. L. Anderson, M. A. Nowak and A. L. Hill, "Population structure across scales facilitates coexistence and spatial heterogeneity of antibiotic-resistant infections", PLoS Computational Biology 16 (2020) e1008010, Results ("Absence of coexistence in an unstructured population", Figure 3A–C) and Methods ("Model equations", Equation 1), <https://doi.org/10.1371/journal.pcbi.1008010>, PMCID: PMC7365476.
