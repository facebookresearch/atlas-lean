# Kelly network utility maximization primal and dual decomposition

Kelly's network utility maximization (NUM) problem casts decentralized bandwidth sharing as a strictly concave optimization problem whose Lagrangian dual decomposes into per-source rate choices and per-link shadow prices.

Consider the [network rate-allocation model](../fairness-of-rate-allocations/network-model-and-feasible-rate-allocations.md) with finite link set $J$ of capacities $C_j > 0$, finite route/user set $R$ where each route $r \in R$ is a nonempty subset of $J$, and binary routing matrix $A \in \{0, 1\}^{|J| \times |R|}$ with $A_{jr} = 1$ iff $j \in r$. Associate to each user $r \in R$ an increasing, strictly concave, continuously differentiable utility function $U_r : [0, \infty) \to \mathbb{R}$ (with $U_r(x_r)$ allowed to take $-\infty$ at $0$, e.g., $w_r \log x_r$, when optimizing over $x_r > 0$).

**System problem $\mathrm{SYSTEM}(U, A, C)$.** Maximize aggregate utility over nonnegative feasible rate vectors $x = (x_r)_{r \in R}$:

$$
\max_{x \ge 0} \sum_{r \in R} U_r(x_r) \qquad \text{subject to} \qquad A x \le C.
$$

**User/Network decomposition.** Given willingness-to-pay weights $w = (w_r)_{r \in R}$ with $w_r \ge 0$ and route prices $\lambda_r > 0$:
1. $\mathrm{USER}_r(U_r; \lambda_r)$ maximizes $U_r(w_r / \lambda_r) - w_r$ over $w_r \ge 0$.
2. $\mathrm{NETWORK}(A, C; w)$ maximizes $\sum_{r \in R} w_r \log x_r$ over $x > 0$ subject to $A x \le C$ (weighted [proportional fairness](../fairness-of-rate-allocations/proportionally-fair-rate-allocations.md)).

**Lagrangian dual $\mathrm{DUAL}(A, C; w)$.** Introducing nonnegative link shadow prices $\mu = (\mu_j)_{j \in J} \ge 0$, the KKT optimality conditions for $\mathrm{NETWORK}(A, C; w)$ are

$$
x_r = \frac{w_r}{\sum_{j \in r} \mu_j}, \qquad \mu \ge 0, \qquad A x \le C, \qquad \mu^\top (C - A x) = 0,
$$

yielding (up to additive constants independent of $\mu$) the dual problem

$$
\max_{\mu \ge 0} \left[ \sum_{r \in R} w_r \log\!\left(\sum_{j \in r} \mu_j\right) - \sum_{j \in J} \mu_j C_j \right].
$$

## Depends on

- [Network model and feasible rate allocations](../fairness-of-rate-allocations/network-model-and-feasible-rate-allocations.md)
- [Proportional fairness maximizes the sum of logarithms](../fairness-of-rate-allocations/proportional-fairness-maximizes-the-sum-of-logarithms.md)
- [Utility-fair rate allocations](../fairness-of-rate-allocations/utility-fair-rate-allocations.md)

## Proof depends on

- [Network model and feasible rate allocations](../fairness-of-rate-allocations/network-model-and-feasible-rate-allocations.md)
- [Proportional fairness maximizes the sum of logarithms](../fairness-of-rate-allocations/proportional-fairness-maximizes-the-sum-of-logarithms.md)

## Sources

- F. P. Kelly, A. K. Maulloo and D. K. H. Tan, "Rate Control for Communication Networks: Shadow Prices, Proportional Fairness and Stability", *Journal of the Operational Research Society* 49(3):237–252, 1998, [doi:10.1057/palgrave.jors.2600523](https://doi.org/10.1057/palgrave.jors.2600523), Section "Outline of results", Equations (1)–(4).
- R. Srikant, *The Mathematics of Internet Congestion Control*, Birkhäuser, 2004, [doi:10.1007/978-0-8176-8216-3](https://doi.org/10.1007/978-0-8176-8216-3), Chapter 2.
