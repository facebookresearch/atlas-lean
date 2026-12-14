# Endemic equilibria of the SIS epidemic under prevalence-dependent activation

In the [activity-driven SIS model](degree-based-mean-field-threshold-of-the-activity-driven-sis-epidemic.md), the nodes fall into [degree classes](../../activation-params.md) $d$, of degree $\deg_d > 0$ and mass $m_d > 0$; $x_d$ is the infected fraction of class $d$ and $\bar x = \sum_t m_t x_t$ the publicly known prevalence. Suppose each node chooses whether to activate by comparing a unit activation benefit with an expected infection loss $L\beta \deg_d\, \bar x$. In the fully rational limit of the quantal response equilibrium, susceptible nodes of class $d$ activate exactly when $\bar x \le \theta_d = 1/(L\beta \deg_d)$, and infected nodes, whose activation cost exceeds the benefit, stay inactive. The [closed-loop DBMF dynamics](../../closed-loop-map.md) is the variable-structure map

$$
x_d \mapsto \begin{cases} (1-\delta)\, x_d + (1 - x_d)\, \beta \deg_d\, \bar x, & \bar x \le \theta_d, \\ (1-\delta)\, x_d, & \bar x > \theta_d. \end{cases}
$$

For a set $S$ of classes, the [always-active dynamics](../../always-active-map.md) on $S$ maps $x_d$ to $(1-\delta) x_d + (1 - x_d)\, \beta \deg_d \sum_{t \in S} m_t x_t$ for $d \in S$ and to $(1-\delta) x_d$ for $d \notin S$, and $\bar x^{**}(S)$ is the [largest prevalence](../../endemic-prevalence.md) $\sum_{t \in S} m_t x_t$ of one of its equilibria in the box $[0,1]^p$.

**Theorem.** Let $\beta, \delta, L > 0$, let the classes $d_1 < \dots < d_p$ have strictly increasing degrees, and let $\delta < \beta \sum_d m_d \deg_d$. Write $\mathcal{D}_j = \{d_1,\dots,d_j\}$, and let $d_r$ be the largest class with $\bar x^{**}(\mathcal{D}_r) \le \theta_{d_r}$. Then the closed-loop dynamics has an equilibrium other than $0$ in the box $[0,1]^p$ if and only if $d_r = d_p$, or $\theta_{d_j} < \bar x^{**}(\mathcal{D}_r)$ for every class $d_j > d_r$. In that case it has exactly one such equilibrium $x^*_{cl}$; the equilibria other than $0$ in the box of the closed-loop dynamics are those of the always-active dynamics on $\mathcal{D}_r$; and $x^*_{cl}$ is positive on the classes of $\mathcal{D}_r$ and $0$ on the classes $d > d_r$.

## Sources

- Ashish R. Hota, Tanya Sneh, Kavish Gupta, "Impacts of Game-Theoretic Activation on Epidemic Spread over Dynamical Networks", SIAM Journal on Control and Optimization 60 (2022), S92–S118, <https://doi.org/10.1137/20m1376923>. Published version of arXiv:2011.00445, cited next; locators there refer to the arXiv version.
- Ashish R. Hota, Tanya Sneh, Kavish Gupta, "Impacts of Game-Theoretic Activation on Epidemic Spread over Dynamical Networks", arXiv (2020). Section "A-SIS Epidemic under Game-Theoretic Activation", subsection "Analysis of Closed-Loop Dynamics": the always-active SIS proposition (Proposition 4.7), the endemic monotonicity proposition (Proposition 4.8) and the main closed-loop theorem, Theorem 4.9, item 2. <https://doi.org/10.48550/arXiv.2011.00445> Theorem 4.9 is stated there for $\beta, \delta \in (0, 1]$, integer degrees and $\beta d_p \le 1$; the statement above holds without these assumptions.
