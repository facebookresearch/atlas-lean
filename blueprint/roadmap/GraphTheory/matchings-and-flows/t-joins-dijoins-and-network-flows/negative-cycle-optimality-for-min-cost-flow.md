# Negative-cycle optimality criterion for minimum-cost flows

A feasible network flow with prescribed vertex supplies and capacity bounds has minimum total cost if and only if its residual network contains no directed cycle of negative cost, equivalently if and only if there exist vertex potentials making every residual reduced cost nonnegative.

Let $D = (V, A)$ be a finite directed graph with real lower and upper arc capacities $l \le u$ ($l, u : A \to \mathbb{R}$), real arc costs $c : A \to \mathbb{R}$, and vertex supplies $b : V \to \mathbb{R}$ with $\sum_{v \in V} b(v) = 0$. Let $f : A \to \mathbb{R}$ be a feasible flow ($l \le f \le u$ and $f(\delta^{\mathrm{out}}(v)) - f(\delta^{\mathrm{in}}(v)) = b(v)$ for all $v \in V$), and let $N_f$ be its residual network (forward arc $a = (x, y)$ of cost $c(a)$ when $f(a) < u(a)$; reverse arc $a^{-1} = (y, x)$ of cost $-c(a)$ when $f(a) > l(a)$). Then the following three conditions are equivalent:

1. $f$ minimizes $\sum_{a \in A} c(a) g(a)$ over all feasible flows $g$ with supplies $b$ and bounds $l \le g \le u$.
2. $N_f$ contains no directed cycle of strictly negative total cost.
3. There exists a vertex potential $\pi : V \to \mathbb{R}$ such that every arc $(x, y)$ of $N_f$ with residual cost $c_f(x, y)$ satisfies the reduced-cost condition

$$
c_f(x, y) + \pi(x) - \pi(y) \ge 0.
$$

## Proof idea

For (1) $\Rightarrow$ (2), if $N_f$ had a negative-cost directed cycle $C$ with bottleneck residual capacity $\varepsilon > 0$, pushing $\varepsilon$ units around $C$ would produce a feasible flow $g$ with $c^\top g = c^\top f + \varepsilon c_f(C) < c^\top f$, contradicting optimality. For (2) $\Rightarrow$ (3), add a super-source $s_0$ with zero-cost arcs to every $v \in V$ and let $\pi(v)$ be the shortest-path distance from $s_0$ to $v$ in $N_f$ (well-defined because $N_f$ has no negative cycle); the triangle inequality gives $\pi(y) \le \pi(x) + c_f(x, y)$ on every residual arc. For (3) $\Rightarrow$ (1), any feasible flow $g$ satisfies $g - f$ is a circulation decomposable into nonnegative flows on cycles of $N_f$, and the potential-certificate identity gives $c^\top g - c^\top f \ge 0$.

## Depends on

- [Feasible flow](../max-flow-min-cut-theorem/is-feasible-flow.md)
- [Reduced-cost optimality certificate for minimum-cost flow](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/potential-certificate-for-minimum-cost-flow.md)

## Proof depends on

- [Reduced-cost optimality certificate for minimum-cost flow](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/potential-certificate-for-minimum-cost-flow.md)

## Sources

- M. Klein, "A primal method for minimal cost flows with applications to the assignment and transportation problems", *Management Science* 14(3) (1967), 205–220, <https://doi.org/10.1287/mnsc.14.3.205>
- R. K. Ahuja, T. L. Magnanti, and J. B. Orlin, *Network Flows: Theory, Algorithms, and Applications*, Prentice Hall, 1993, §9.3, Theorems 9.1 and 9.3.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §12.2, Theorem 12.1, <https://link.springer.com/book/9783540443896>
