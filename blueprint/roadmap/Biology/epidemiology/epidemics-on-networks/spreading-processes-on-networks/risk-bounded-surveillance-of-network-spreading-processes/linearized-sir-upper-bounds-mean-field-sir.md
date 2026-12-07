# Linearized SIR upper-bounds mean-field SIR

This page compares the mean-field SIR system on a directed network with its linearization at the infection-free equilibrium. It asks when the solution of the linear system dominates the mean-field solution started in the probabilistic SIR domain.

Let $\mathcal{G}$ be a directed network on $n$ nodes with edge set $\mathcal{E}$ without self-loops, so $(i,j) \in \mathcal{E}$ implies $i \ne j$. Let $\beta_{ij} \ge 0$ be the spreading rates for $(i,j) \in \mathcal{E}$, with $\beta_{ij} = 0$ otherwise, and let $\delta_i \ge 0$ be the recovery rates. Let $\chi_i(t)$, $z_i(t)$ solve the mean-field system

$$\dot\chi_i = (1 - \chi_i - z_i)\sum_{j=1}^n \beta_{ij}\chi_j - \delta_i \chi_i, \qquad \dot z_i = \delta_i \chi_i ,$$

and write $\chi(t)$, $z(t)$ for the vectors with entries $\chi_i(t)$, $z_i(t)$. Let $A$ be the Metzler matrix (all off-diagonal entries non-negative) with $a_{ii} = -\delta_i$, $a_{ij} = \beta_{ij}$ for $(i,j) \in \mathcal{E}$ and $a_{ij} = 0$ otherwise, and let $x(t) \in \mathbb{R}^n$ solve the linearization $\dot x = A x$. Inequalities between vectors hold entrywise.

**Lemma.** Suppose that $\chi(0) \ge 0$, $z(0) \ge 0$ and $\chi_i(0) + z_i(0) \le 1$ for every node $i$. Under these hypotheses, if $x(0) \ge \chi(0)$ then $x(t) \ge \chi(t)$ for all $t \ge 0$.

## Expansion

The set $\chi \ge 0$, $z \ge 0$, $\chi + z \le 1$ is invariant under the mean-field flow, so the factor $1 - \chi_i - z_i \in [0,1]$ multiplying the infection pressure stays in $[0,1]$ and $\dot\chi \le A\chi$. The factor is dropped in the linearization, and because $A$ is Metzler the flow of $\dot x = Ax$ is order-preserving, giving $x \ge \chi$.

## Sources

- Vera L. J. Somers, Ian R. Manchester, "Minimizing the Risk of Spreading Processes via Surveillance Schedules and Sparse Control", IEEE Transactions on Control of Network Systems 10 (2023), 394–406, <https://doi.org/10.1109/tcns.2022.3203359>. Published version of arXiv:2107.05878, cited next; locators there refer to the arXiv version.
- Vera L. J. Somers, Ian R. Manchester, "Minimizing the Risk of Spreading Processes via Surveillance Schedules and Sparse Control", arXiv (2021). Lemma 2. <https://doi.org/10.48550/arXiv.2107.05878>
