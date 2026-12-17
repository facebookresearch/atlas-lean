# Raghavan–Tompson randomized rounding for global routing

Raghavan and Tompson introduced randomized rounding: choosing each commodity's single path at random according to an optimal fractional multicommodity flow yields, with high probability, congestion bounded by a Chernoff threshold in the fractional optimum $W^{\ast}$, giving an $O(\log m/\log\log m)$-approximation.

**Theorem (Raghavan and Tompson, 1987).** Let $G = (V, E)$ be an undirected graph with $m = |E| \ge 3$ edges and let $(s_1, t_1), \dots, (s_k, t_k)$ be pairs of vertices with $s_i \ne t_i$ and $s_i$ and $t_i$ connected in $G$. The *congestion* of a choice of paths $P_1, \dots, P_k$, with $P_i$ joining $s_i$ to $t_i$, is $\max_{e \in E} |\{i : e \in P_i\}|$. Let $W^{\ast} > 0$ be the optimum of the linear relaxation in which each pair sends one unit of flow, split arbitrarily over $s_i$–$t_i$ paths, and the congestion bounds the total flow through every edge. Choose, independently for each $i$, one path of a path decomposition of an optimal fractional flow of pair $i$, each path with probability equal to its flow value. Let $\tau(W^{\ast}, m)$ be the least real $\tau \ge e\,W^{\ast}$ with $(e W^{\ast}/\tau)^{\tau} \le m^{-2}$. Then, with probability at least $1 - 1/m$, the chosen paths have congestion at most $\tau(W^{\ast}, m)$. Consequently there is an absolute constant $C$ such that the congestion is at most $C\, W^{\ast}$ when $W^{\ast} \ge \ln m$, and at most $C \max\{W^{\ast}, 1\} \cdot \frac{\ln m}{\ln \ln m}$ in general; since every integral routing has congestion at least $\max\{W^{\ast}, 1\}$, minimum-congestion integral routing admits a randomized polynomial-time $O(\log m / \log \log m)$-approximation. (A bound of the form $C(W^{\ast} + \ln m/\ln\ln m)$ is false in general: disjoint gadgets with $W^{\ast}$ of order $\ln m/\ln\ln m$ can have some edge load exceed it by an unbounded factor.)

## Expansion

The relaxation is a linear program of polynomial size (in edge-flow form) that is solved in polynomial time; every feasible flow of pair $i$ decomposes into at most $m$ paths after removing cycles, giving the sampling distribution. For a fixed edge $e$, the number $X_e$ of chosen paths through $e$ is a sum of independent Bernoulli variables with mean $\mu_e \le W^{\ast}$. The multiplicative Chernoff bound $\Pr[X \ge \tau] \le (e\mu/\tau)^{\tau}$ for $\tau \ge e\mu$, which is monotone in $\mu$, gives $\Pr[X_e \ge \tau(W^{\ast}, m)] \le m^{-2}$, and a union bound over the $m$ edges finishes the proof. Solving $\tau \ln(\tau/(eW^{\ast})) \ge 2 \ln m$ shows $\tau = O(W^{\ast})$ when $W^{\ast} \ge \ln m$ and $\tau = O\bigl(\ln m / \ln(\ln m / W^{\ast})\bigr)$ when $W^{\ast} < \ln m$; dividing by $\max\{W^{\ast}, 1\}$ gives the $O(\ln m/\ln\ln m)$ ratio in both regimes.

Key unstated prerequisites needed before this node is ready for formalization:

- Path decomposition of a single-commodity flow into at most $m$ paths and cycles, with cycles removable without increasing edge loads.
- The multiplicative Chernoff bound $\Pr[X \ge \tau] \le (e \mu / \tau)^{\tau}$ for sums of independent Bernoulli variables, and its monotonicity in the mean.
- Polynomial-time solvability of the fractional multicommodity flow relaxation by linear programming.

## Depends on

- [Multicommodity flows and sparsest cuts](../../../GraphTheory/matchings-and-flows/t-joins-dijoins-and-network-flows/multicommodity-flow-and-sparsest-cut.md)

## Proof depends on

- [Multicommodity flows and sparsest cuts](../../../GraphTheory/matchings-and-flows/t-joins-dijoins-and-network-flows/multicommodity-flow-and-sparsest-cut.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)
- [Linear programs are solvable in polynomial time](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md)

## Sources

- P. Raghavan and C. D. Tompson, "Randomized rounding: a technique for provably good algorithms and algorithmic proofs", Combinatorica 7(4) (1987), 365–374, [https://doi.org/10.1007/bf02579324](https://doi.org/10.1007/bf02579324) (the global wiring theorem via randomized rounding with Chernoff-type deviation bounds, in the section on routing in gate arrays; the author's name is printed as Tompson in the published paper and its bibliographic record).
