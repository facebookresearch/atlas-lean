# Node-impact LP feasible iff A - rI is Hurwitz

This page concerns the linear constraints that define the node impact vector of a discounted linear spreading model on a directed network. It asks for which discount rates these constraints can be satisfied, and how this relates to the spectral abscissa of the state matrix.

Let $\mathcal{G}$ be a directed network on $n$ nodes with edge set $\mathcal{E}$, spreading rates $\beta_{ij} \ge 0$ for $(i,j) \in \mathcal{E}$ and recovery rates $\delta_i \ge 0$. Let $A$ be the Metzler matrix with $a_{ii} = -\delta_i$, $a_{ij} = \beta_{ij}$ for $(i,j) \in \mathcal{E}$ and $a_{ij} = 0$ otherwise. A matrix is Hurwitz when all its eigenvalues have negative real parts, and $\lambda_{\max}(A)$ is the spectral abscissa of $A$, the largest real part of its eigenvalues. Let $C$ be a non-negative row cost vector and $r \ge 0$ a discount rate. Inequalities between vectors hold entrywise. A discount rate $r$ is admissible when the constraints below are feasible for it.

**Theorem.** Consider the constraints $p \ge 0$, $p^{\mathsf T}A - r p^{\mathsf T} \le -C$ on $p \in \mathbb{R}^n$. If $C$ is entrywise positive, these constraints are feasible if and only if $A - rI$ is Hurwitz, i.e. the spectral abscissa satisfies $\lambda_{\max}(A) < r$; minimizing the admissible discount rate is therefore an upper-bound surrogate for minimizing $\lambda_{\max}(A)$. Entrywise positivity of $C$ cannot be weakened to non-negativity: for $C = 0$, $p = 0$ is feasible for every $A$.

## Sources

- Vera L. J. Somers, Ian R. Manchester, "Minimizing the Risk of Spreading Processes via Surveillance Schedules and Sparse Control", IEEE Transactions on Control of Network Systems 10 (2023), 394–406, <https://doi.org/10.1109/tcns.2022.3203359>. Published version of arXiv:2107.05878, cited next; locators there refer to the arXiv version.
- Vera L. J. Somers, Ian R. Manchester, "Minimizing the Risk of Spreading Processes via Surveillance Schedules and Sparse Control", arXiv (2021). Corollary 1. <https://doi.org/10.48550/arXiv.2107.05878>
