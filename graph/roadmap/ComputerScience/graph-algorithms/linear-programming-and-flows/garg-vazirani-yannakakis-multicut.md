# Garg–Vazirani–Yannakakis theorem: $O(\log k)$ approximation and flow-cut gap for Minimum Multicut

The Minimum Multicut problem on undirected graphs with $k$ terminal pairs admits an $O(\log k)$-approximation via LP rounding and region growing, bounding the multicommodity max-flow min-cut gap by $O(\log k)$.

**Theorem (Garg, Vazirani, and Yannakakis, 1996).** Let $G = (V, E, c)$ be an undirected graph with nonnegative edge capacities $c : E \to \mathbb{R}_{\ge 0}$ and $k \ge 2$ source-sink pairs $(s_1, t_1), \dots, (s_k, t_k)$ with $s_i \neq t_i$. Let $F^*$ be the value of a *maximum sum multicommodity flow* (maximizing $\sum_{i=1}^k f_i$, where $f_i$ is the amount of commodity $i$ routed between $s_i$ and $t_i$ subject to total flow on each edge $e$ being at most $c(e)$—equivalently, by LP duality, the value of the standard distance LP relaxation for Minimum Multicut). Then there is a polynomial-time algorithm computing a multicut $C \subseteq E$ separating every pair $(s_i, t_i)$ whose capacity satisfies

$$
c(C) = O(\log k) \cdot F^* \le O(\log k) \cdot \mathrm{OPT}_{\mathrm{MC}}(G)
$$

(specifically $c(C) \le 4 \ln(k + 1) \cdot F^*$ in the textbook analysis of Vazirani, 2001, Chapter 20).

## Depends on

- [Multicommodity flows and sparsest cuts](../../../GraphTheory/matchings-and-flows/network-flows/t-joins-dijoins-and-network-flows/multicommodity-flow-and-sparsest-cut.md)
- [Feasible instances of MULTICUT](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/multiway-matching-and-connected-cuts/multi-cut-feasible.md)

## Proof depends on

- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Expansion

Add planned prerequisite pages for maximum sum multicommodity flow (note that [Multicommodity flows and sparsest cuts](../../../GraphTheory/matchings-and-flows/network-flows/t-joins-dijoins-and-network-flows/multicommodity-flow-and-sparsest-cut.md) defines concurrent flow) and the optimization form of Minimum Multicut (extending [Feasible instances of MULTICUT](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/multiway-matching-and-connected-cuts/multi-cut-feasible.md)). Formalize the Minimum Multicut LP relaxation (assigning nonnegative lengths $d(e)$ to edges so every $s_i$–$t_i$ path has length at least $1$, minimizing $\sum_e c(e) d(e)$) and its dual via [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md). Implement the Garg–Vazirani–Yannakakis region-growing rounding algorithm (adapting Leighton–Rao's region-growing technique): iteratively pick an unseparated source $s_i$, grow a metric ball $B(s_i, r)$ of radius $r < 1/2$, define the volume $V(r) = \frac{F^*}{k} + \sum_{e \subseteq B(s_i, r)} c(e) d(e) + \sum_{e \in \delta(B(s_i, r))} c(e) (r - \mathrm{dist}(s_i, u_e))$, and prove by piecewise-linear calculus that some radius $r < 1/2$ satisfies $c(\delta(B(s_i, r))) \le 2 \ln(k + 1) V(r)$. Charge cut capacities to disjoint ball volumes to obtain $c(C) \le 4 \ln(k + 1) F^*$. (The matching $\Omega(\log k)$ tightness on constant-degree expanders belongs on a companion page.)

## Sources

- N. Garg, V. V. Vazirani, and M. Yannakakis, "Approximate max-flow min-(multi)cut theorems and their applications", *SIAM Journal on Computing* 25(2) (1996), 235–251 (conference version: *STOC 1993*, 698–707).
- V. V. Vazirani, *Approximation Algorithms*, Springer, 2001, Chapter 20.
