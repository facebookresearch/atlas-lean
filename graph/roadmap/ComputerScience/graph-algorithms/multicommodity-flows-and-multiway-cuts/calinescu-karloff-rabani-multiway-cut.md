# Călinescu–Karloff–Rabani multiway cut rounding

Călinescu, Karloff and Rabani gave a geometric relaxation of multiway cut that embeds the vertices in a simplex, and a rounding of it that achieves approximation ratio $3/2 - 1/k$ for $k$ terminals, improving on the ratio $2 - 2/k$ of isolating cuts.

**Theorem (Călinescu, Karloff and Rabani, 2000).** Let $G = (V, E)$ be an undirected graph with nonnegative edge weights $w$ and let $t_1, \dots, t_k \in V$ be $k \ge 2$ distinct terminals. A *multiway cut* is a set $F \subseteq E$ such that no two terminals are connected in $(V, E \setminus F)$. Let $\Delta_k = \{x \in \mathbb{R}^{k}_{\ge 0} : \sum_i x_i = 1\}$ and consider the relaxation

$$
\mathrm{LP} = \min \Big\{ \tfrac12 \sum_{uv \in E} w(uv)\, \lVert x_u - x_v \rVert_1 \ :\ x \colon V \to \Delta_k,\ x_{t_i} = e_i \text{ for } 1 \le i \le k \Big\}.
$$

There is a randomized polynomial-time algorithm that, from an optimal solution of this relaxation, produces a multiway cut whose expected weight is at most $(3/2 - 1/k)\,\mathrm{LP}$, and it can be derandomized. Hence the multiway cut problem has a deterministic polynomial-time $(3/2 - 1/k)$-approximation, and the integrality ratio of the relaxation is at most $3/2 - 1/k$.

## Expansion

The relaxation is a linear program after introducing variables for the coordinatewise absolute differences, so it is solved in polynomial time. The rounding picks a uniformly random threshold $\rho \in (0, 1)$ and a uniformly random permutation $\sigma$ of the terminals, and assigns each vertex $u$ to the first terminal $\sigma(j)$ in the order for which $x_u(\sigma(j)) \ge \rho$, the last terminal taking all remaining vertices. An edge $uv$ is cut with probability at most $(3/2 - 1/k) \cdot \tfrac12 \lVert x_u - x_v \rVert_1$; the proof first reduces to edges whose endpoints differ in exactly two coordinates by subdividing edges along straight segments in the simplex, then computes the cutting probability directly. Derandomization enumerates the polynomially many relevant thresholds and uses conditional expectations over permutations.

The formal plan needs the LP formulation, the reduction to two-coordinate edges, and the per-edge probability bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Multiway cut instances and the definition of feasibility (pairwise disconnection of the terminals).
- Polynomial-time solvability of linear programs, applied to the simplex relaxation written with auxiliary difference variables.
- The subdivision lemma reducing the analysis to edges whose endpoint embeddings differ in at most two coordinates.
- The per-edge cut-probability bound $(3/2 - 1/k)\cdot \tfrac12 \lVert x_u - x_v \rVert_1$ for the random-threshold, random-order rounding.

## Depends on

- [Multiway cut instances](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/multiway-cut/multiway-cut-instance.md)

## Proof depends on

- [Multiway cut instances](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/multiway-cut/multiway-cut-instance.md)
- [Linear programs are solvable in polynomial time](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md)

## Sources

- G. Călinescu, H. Karloff and Y. Rabani, "An improved approximation algorithm for MULTIWAY CUT", Journal of Computer and System Sciences 60(3) (2000), 564–574, [https://doi.org/10.1006/jcss.1999.1687](https://doi.org/10.1006/jcss.1999.1687) (main result, as stated in the abstract).
