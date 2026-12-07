# Linear cost-to-go bound on SIS outbreak cost

This page concerns the discounted cost of an outbreak of a mean-field SIS spreading process on a network whose spreading and recovery rates change over a finite number of stages. It asks how a linear function of the initial state, built stage by stage, can certify an upper bound on that cost.

**Model.** On a graph with $n$ nodes, let $x_i^k \in [0,1]$ be the probability that node $i$ is infected at stage $k$, and let $x^k = (x_1^k,\dots,x_n^k)^T$. With step length $h > 0$, spreading rates $\beta_{ij}^k$ from node $j$ to node $i$ and recovery rates $\delta_i^k$ in force at stage $k$, the discrete-time mean-field SIS dynamics are

$$
x_i^{k+1} = x_i^k + h(1 - x_i^k)\sum_{j} \beta_{ij}^k x_j^k - h\delta_i^k x_i^k,
$$

which keep $x^k \in [0,1]^n$ when $h\delta_i^k \le 1$ and $h\sum_j \beta_{ij}^k < 1$. The **risk** of an outbreak is the discounted cost $J(x^1) = \sum_{k \ge 1} \alpha^k C x^k$, with nonnegative row vector $C = [c_1,\dots,c_n]$ and $\alpha \in (0,1]$. At each stage $k = 1,\dots,K$, resources may lower edge spreading rates within $0 < \underline\beta_{ij}^k \le \beta_{ij}^k \le \bar\beta_{ij}^k$ or raise recovery rates within $0 < \underline\delta_i^k \le \delta_i^k \le \bar\delta_i^k$, and the changes persist, so the stage-$K$ rates stay in force for all $k \ge K$. Linearizing at the disease-free state gives the positive system $x^{k+1} = A^k x^k$ with $a^k_{ii} = 1 - h\delta_i^k$, $a^k_{ij} = h\beta_{ij}^k$ for edges $(i,j)$, and $a^k_{ij} = 0$ otherwise. Inequalities between row vectors hold elementwise.

**Proposition.** Suppose there are elementwise nonnegative row vectors $p^1,\dots,p^K$ with

$$
p^k \ge C + \alpha\, p^{k+1} A^k \quad (k = 1,\dots,K-1), \qquad p^K \ge C + \alpha\, p^K A^K.
$$

Then $p^1 x^1 \ge J(x^1)$ for the nonlinear dynamics as well as the linear one.

## Depends on

- [Spectral radius and die-out of SIS epidemics](../../../stochastic-epidemic-models/sis-extinction-times-on-finite-graphs/prob-ne-empty-le.md)

## Proof depends on

None.

## Expansion

Since $(1 - x_i) \le 1$, the nonlinear trajectory is dominated componentwise by the linear positive system. Positive systems with nonnegative linear stage costs admit linear value functions. Unrolling the inequalities gives $p^1 x^1 \ge \sum_k \alpha^k C x^k$, and the stationary tail inequality $p^K \ge C + \alpha p^K A^K$ bounds the infinite horizon.

## Sources

- Vera L. J. Somers, Ian R. Manchester, "Multi-Stage Sparse Resource Allocation for Control of Spreading Processes over Networks", in 2022 American Control Conference (ACC) (2022), 3632–3639, <https://doi.org/10.23919/acc53348.2022.9867834>. Published version of arXiv:2110.07755, cited next; locators there refer to the arXiv version.
- Vera L. J. Somers, Ian R. Manchester, "Multi-Stage Sparse Resource Allocation for Control of Spreading Processes over Networks", arXiv (2021). Proposition 1 (Section III.B). <https://doi.org/10.48550/arXiv.2110.07755>
