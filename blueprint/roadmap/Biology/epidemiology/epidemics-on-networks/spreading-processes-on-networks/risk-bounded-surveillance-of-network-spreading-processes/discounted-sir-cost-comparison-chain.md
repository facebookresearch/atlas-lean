# Discounted SIR cost comparison chain

This page compares three discounted costs of an outbreak on a directed network: one for the stochastic SIR process, one for its mean-field approximation and one for its linearization. It asks how these costs are ordered when all three models start from the same initial infection probabilities.

Let $\mathcal{G}$ be a directed network on $n$ nodes with edge set $\mathcal{E}$, spreading rates $\beta_{ij} \ge 0$ for $(i,j) \in \mathcal{E}$ (and $\beta_{ij} = 0$ otherwise) and recovery rates $\delta_i \ge 0$. In the stochastic network SIR process each node $i$ is susceptible, infected or removed, and $X_i(t) \in \{0,1\}$ indicates that node $i$ is infected at time $t$. A susceptible node $i$ becomes infected at rate $\sum_{j=1}^n \beta_{ij} X_j(t)$, and an infected node $i$ is removed at rate $\delta_i$. Write $\mathbb{E}[X(t)]$ for the vector of infection probabilities $\mathbb{E}[X_i(t)]$. Let $\chi_i(t)$, $z_i(t)$ solve the mean-field system

$$\dot\chi_i = (1 - \chi_i - z_i)\sum_{j=1}^n \beta_{ij}\chi_j - \delta_i \chi_i, \qquad \dot z_i = \delta_i \chi_i ,$$

with $\chi(t)$ the vector of the $\chi_i(t)$. Let $A$ be the Metzler matrix with $a_{ii} = -\delta_i$, $a_{ij} = \beta_{ij}$ for $(i,j) \in \mathcal{E}$ and $a_{ij} = 0$ otherwise, and let $x$ solve the linearization $\dot x = A x$. For a non-negative row cost vector $C$ and discount rate $r \ge 0$ define the discounted cost

$$J_M = \int_0^\infty e^{-rt}\, C\, \mathbb{E}[X(t)]\,dt .$$

**Lemma.** Consequently, with $x(0) = \chi(0) = \mathbb{E}[X(0)]$,
$$\int_0^\infty e^{-rt} C x(t)\,dt \;\ge\; \int_0^\infty e^{-rt} C \chi(t)\,dt \;\ge\; J_M .$$

## Sources

- Vera L. J. Somers, Ian R. Manchester, "Minimizing the Risk of Spreading Processes via Surveillance Schedules and Sparse Control", IEEE Transactions on Control of Network Systems 10 (2023), 394–406, <https://doi.org/10.1109/tcns.2022.3203359>. Published version of arXiv:2107.05878, cited next; locators there refer to the arXiv version.
- Vera L. J. Somers, Ian R. Manchester, "Minimizing the Risk of Spreading Processes via Surveillance Schedules and Sparse Control", arXiv (2021). Lemma 3. <https://doi.org/10.48550/arXiv.2107.05878>
