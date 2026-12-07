# Node impact vector of the linear SIR cost

This page concerns the discounted cost of the linearized SIR dynamics on a directed network as a function of the initial state. It asks for the structure of this cost-to-go, how its per-node weights can be computed, and what they say about outbreaks seeded at single nodes.

Let $\mathcal{G}$ be a directed network on $n$ nodes with edge set $\mathcal{E}$, spreading rates $\beta_{ij} \ge 0$ for $(i,j) \in \mathcal{E}$ (and $\beta_{ij} = 0$ otherwise) and recovery rates $\delta_i \ge 0$. In the stochastic network SIR process each node $i$ is susceptible, infected or removed, and $X_i(t) \in \{0,1\}$ indicates that node $i$ is infected at time $t$. A susceptible node $i$ becomes infected at rate $\sum_{j=1}^n \beta_{ij} X_j(t)$, and an infected node $i$ is removed at rate $\delta_i$. Write $\mathbb{E}[X(t)]$ for the vector of infection probabilities $\mathbb{E}[X_i(t)]$.

Let $A$ be the Metzler matrix (all off-diagonal entries non-negative) with $a_{ii} = -\delta_i$, $a_{ij} = \beta_{ij}$ for $(i,j) \in \mathcal{E}$ and $a_{ij} = 0$ otherwise, and let $x$ solve the linearization $\dot x = A x$. Write $\lambda_{\max}(A)$ for the spectral abscissa of $A$, the largest real part of its eigenvalues. A matrix is Hurwitz when all its eigenvalues have negative real parts. For a non-negative row cost vector $C$ and discount rate $r \ge 0$ define the discounted costs

$$J_M = \int_0^\infty e^{-rt}\, C\, \mathbb{E}[X(t)]\,dt, \qquad J_L(x(0)) = \int_0^\infty e^{-rt}\, C\, x(t)\,dt .$$

The expected discounted cost of an outbreak seeded at node $i$ is $J_M$ when node $i$ is infected at time $0$ and all other nodes are susceptible. Write $\|p\|_1 = \sum_{i=1}^n |p_i|$, and let inequalities between vectors hold entrywise.

**Lemma.** If $A - rI$ is Hurwitz, then $J_L(x(0)) = \sum_{i=1}^n p_i x_i(0)$ with the **node impact** vector $p^{\mathsf T} = C\,(rI - A)^{-1} \ge 0$, which is also the optimal solution of the linear program $\min \|p\|_1$ subject to $p \ge 0$, $p^{\mathsf T}A - r p^{\mathsf T} \le -C$; $p_i$ upper-bounds the expected discounted cost of an outbreak seeded at node $i$.

## Expansion

Integrating $e^{-rt} C e^{At} x(0)$ gives $C(rI - A)^{-1}x(0)$ whenever $A - rI$ is Hurwitz, and $(rI - A)^{-1} \ge 0$ for a Metzler $A$ with $\lambda_{\max}(A) < r$, so $p \ge 0$. The LP characterization is the dual (Lyapunov-type) certificate of positive systems: any feasible $p$ dominates $C(rI-A)^{-1}$ entrywise.

## Sources

- Vera L. J. Somers, Ian R. Manchester, "Minimizing the Risk of Spreading Processes via Surveillance Schedules and Sparse Control", IEEE Transactions on Control of Network Systems 10 (2023), 394–406, <https://doi.org/10.1109/tcns.2022.3203359>. Published version of arXiv:2107.05878, cited next; locators there refer to the arXiv version.
- Vera L. J. Somers, Ian R. Manchester, "Minimizing the Risk of Spreading Processes via Surveillance Schedules and Sparse Control", arXiv (2021). Lemma 4. <https://doi.org/10.48550/arXiv.2107.05878>
