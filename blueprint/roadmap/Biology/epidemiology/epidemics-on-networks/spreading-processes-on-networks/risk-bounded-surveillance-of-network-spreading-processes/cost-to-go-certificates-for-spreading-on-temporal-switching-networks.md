# Cost-to-go certificates for spreading on temporal-switching networks

Let a spreading process run on a sequence of graphs $\mathcal{G}^k = (\mathcal{V},\mathcal{E}^k)$, $k = 1,\dots,K$, with known time-varying spreading rates $\beta^k_{ij} \ge 0$ and recovery rates $\delta^k_i$. With time step $h > 0$ the discrete-time linearized (upper-bounding) model is the positive system $x^{k+1} = A^k x^k$ with

$$a^k_{ii} = 1 - h\delta^k_i \ge 0, \qquad a^k_{ij} = h\beta^k_{ij} \ \ ((i,j) \in \mathcal{E}^k), \qquad a^k_{ij} = 0 \ \text{otherwise},$$

and the discounted finite-horizon cost is $J(x^1) = \sum_{k=1}^K \alpha^k C x^k$ with non-negative row vector $C$ and discount $\alpha \in (0,1]$.

**Proposition (finite horizon).** If there are elementwise non-negative row vectors $p^1,\dots,p^K$ (with $p^{K+1} := 0$) such that

$$p^k \ge C + \alpha\, p^{k+1} A^k, \qquad k = 1,\dots,K,$$

elementwise, then $p^1 x^1 \ge J(x^1)$ for every $x^1 \ge 0$.

**Proposition (infinite horizon).** If future networks are dominated by the last one, $A^K \ge A^k$ for all $k \ge K$, and the inequalities hold for $k = 1,\dots,K-1$ together with $p^K \ge C + \alpha p^K A^K$, then $p^1 x^1$ bounds the cost summed over all $k \ge 1$.

**Proposition (convexity of sparse resource allocation).** Let resources reduce spreading rates and raise recovery rates within the ranges

$$0 < \underline{\beta}^k_{ij} \le \beta^k_{ij} \le \overline{\beta}^k_{ij}, \qquad 0 < \underline{\delta}^k_i \le \delta^k_i \le \overline{\delta}^k_i < \overline{\Delta},$$

at the logarithmic costs (the source's (9)-(10))

$$u^k_{ij} = f_{ij}(\beta^k_{ij}) = w^k_{ij}\log\frac{\overline{\beta}^k_{ij}}{\beta^k_{ij}}, \qquad v^k_i = g_i(\overline{\Delta} - \delta^k_i) = w^k_{ii}\log\frac{\overline{\Delta} - \underline{\delta}^k_i}{\overline{\Delta} - \delta^k_i},$$

with weights $w^k_{ij}, w^k_{ii} > 0$, under per-step budgets $\sum_{ij} u^k_{ij} + \sum_i v^k_i \le \Gamma^k$ and a total budget $\sum_{k=1}^K\big(\sum_{ij} u^k_{ij} + \sum_i v^k_i\big) \le \Gamma_{\mathrm{tot}}$. If $h\overline{\Delta} < 1$, then minimizing the worst-node risk bound $\max_i \hat{x}^1_i p^1_i$ subject to the certificate inequalities (or minimizing total resources subject to a risk bound) is equivalent, under $y^k_i = \log p^k_i$, to an exponential cone program in $(y,u,v)$: with these costs $\beta^k_{ij} = \overline{\beta}^k_{ij}e^{-u^k_{ij}/w^k_{ij}}$ and $\overline{\Delta} - \delta^k_i = (\overline{\Delta} - \underline{\delta}^k_i)e^{-v^k_i/w^k_{ii}}$ enter the certificate constraints as exponentials of affine functions of $(y,u,v)$, so each constraint becomes a log-sum-exp inequality. Since $u, v \ge 0$, the budget constraints are $\ell_1$ constraints and promote sparse allocations. Reweighted $\ell_1$ iterations, which approximate minimum-cardinality allocations, are a heuristic: the source notes that this iterative approach "has no guarantee of convergence or global optimality".

## Depends on

- [Mean-field SIR upper-bounds stochastic SIR](mean-field-sir-upper-bounds-stochastic-sir.md)
- [Linearized SIR upper-bounds mean-field SIR](linearized-sir-upper-bounds-mean-field-sir.md)
- [Discounted SIR cost comparison chain](discounted-sir-cost-comparison-chain.md)
- [Node impact vector of the linear SIR cost](node-impact-vector-of-the-linear-sir-cost.md)
- [Node-impact LP feasible iff A - rI is Hurwitz](node-impact-lp-feasible-iff-a-ri-is-hurwitz.md)

## Expansion

Define $V(x^k, k) = p^k x^k$. Since $x^k \ge 0$ and $p^k \ge C + \alpha p^{k+1}A^k$, one gets $V(x^k,k) \ge Cx^k + \alpha V(x^{k+1},k+1)$; telescoping from $k = 1$ to $K$ with $p^{K+1} = 0$ gives $p^1 x^1 \ge \sum_k \alpha^{k-1} C x^k \ge J(x^1)$ for $\alpha \le 1$. For the infinite horizon, $A^K \ge A^k$ and $p^K \ge 0$ give $p^K \ge C + \alpha p^K A^k$ for all later $k$, so the same telescoping continues indefinitely. After the log transformation each constraint $p^k_j \ge c_j + \alpha\sum_i p^{k+1}_i a^k_{ij}$ becomes a log-sum-exp inequality, which is convex, and the logarithmic resource models enter linearly in the exponents, which is why the equivalence needs these cost models.

## Sources

- Vera L.J. Somers, Ian R. Manchester, "Sparse Resource Allocation for Spreading Processes on Temporal-Switching Networks", IFAC-PapersOnLine 56 (2023), 7387–7393, <https://doi.org/10.1016/j.ifacol.2023.10.356>. Published version of arXiv:2302.02079, cited next; locators there refer to the arXiv version.
- Vera L. J. Somers, Ian R. Manchester, "Sparse Resource Allocation for Spreading Processes on Temporal-Switching Networks", arXiv (2023). Section 2 (model and cost), Proposition 1, Section 3 propositions (exponential cone reformulations), Subsections "Sparsity" and "Infinite Time". <https://doi.org/10.48550/arXiv.2302.02079>
