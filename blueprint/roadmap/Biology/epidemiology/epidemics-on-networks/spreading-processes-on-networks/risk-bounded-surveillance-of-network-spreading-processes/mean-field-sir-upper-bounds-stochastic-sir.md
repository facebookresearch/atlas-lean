# Mean-field SIR upper-bounds stochastic SIR

This page concerns the stochastic SIR process on a directed network and its mean-field ODE approximation. It asks how the mean-field solution compares with the infection probabilities of the stochastic process when both start from the same initial probabilities, under the source's zero-covariance assumption.

Let $\mathcal{G}$ be a directed network on $n$ nodes with edge set $\mathcal{E}$ without self-loops, so $(i,j) \in \mathcal{E}$ implies $i \ne j$. Let $\beta_{ij} \ge 0$ be the spreading rates for $(i,j) \in \mathcal{E}$, with $\beta_{ij} = 0$ otherwise, and let $\delta_i \ge 0$ be the recovery rates. In the stochastic network SIR process each node $i$ is susceptible, infected or removed. $X_i(t) \in \{0,1\}$ indicates that node $i$ is infected at time $t$, $Z_i(t) \in \{0,1\}$ indicates that it is removed, and $S_i(t) = 1 - X_i(t) - Z_i(t)$ indicates that it is susceptible. A susceptible node $i$ becomes infected at rate $\sum_{j=1}^n \beta_{ij} X_j(t)$, and an infected node $i$ is removed at rate $\delta_i$. Write $\mathbb{E}[X_i(t)]$ for the probability that node $i$ is infected at time $t$, and $\mathbb{E}[X(t)]$, $\mathbb{E}[Z(t)]$ for the vectors of the probabilities $\mathbb{E}[X_i(t)]$, $\mathbb{E}[Z_i(t)]$. Let $\chi_i(t)$, $z_i(t)$ solve the mean-field system

$$\dot\chi_i = (1 - \chi_i - z_i)\sum_{j=1}^n \beta_{ij}\chi_j - \delta_i \chi_i, \qquad \dot z_i = \delta_i \chi_i ,$$

and write $\chi(t)$, $z(t)$ for the vectors with entries $\chi_i(t)$, $z_i(t)$.

**Lemma.** Assume that $z(0) = \mathbb{E}[Z(0)]$ and that, for every $t \ge 0$ and all nodes $i \ne j$, the indicators $S_i(t)$ and $X_j(t)$ have zero covariance, that is $\mathbb{E}[S_i(t) X_j(t)] = \mathbb{E}[S_i(t)]\,\mathbb{E}[X_j(t)]$. If $\chi(0) = \mathbb{E}[X(0)]$ then $\chi_i(t) \ge \mathbb{E}[X_i(t)]$ for all $t \ge 0$ and every node $i$.

## Expansion

The exact expectation equations of the process are $\frac{d}{dt}\mathbb{E}[X_i] = \sum_{j} \beta_{ij}\,\mathbb{E}[S_i X_j] - \delta_i \mathbb{E}[X_i]$ and $\frac{d}{dt}\mathbb{E}[Z_i] = \delta_i \mathbb{E}[X_i]$. Under the zero-covariance assumption, $\mathbb{E}[S_i X_j] = (1 - \mathbb{E}[X_i] - \mathbb{E}[Z_i])\,\mathbb{E}[X_j]$, so $(\mathbb{E}[X], \mathbb{E}[Z])$ solves the mean-field system with the same initial values as $(\chi, z)$. The right-hand side is polynomial, so the solution is unique, and the bound holds with equality. Without this assumption the bound can fail for correlated initial states.

## Sources

- Vera L. J. Somers, Ian R. Manchester, "Minimizing the Risk of Spreading Processes via Surveillance Schedules and Sparse Control", IEEE Transactions on Control of Network Systems 10 (2023), 394–406, <https://doi.org/10.1109/tcns.2022.3203359>. Published version of arXiv:2107.05878, cited next; locators there refer to the arXiv version.
- Vera L. J. Somers, Ian R. Manchester, "Minimizing the Risk of Spreading Processes via Surveillance Schedules and Sparse Control", arXiv (2021). Lemma 1. <https://doi.org/10.48550/arXiv.2107.05878>
