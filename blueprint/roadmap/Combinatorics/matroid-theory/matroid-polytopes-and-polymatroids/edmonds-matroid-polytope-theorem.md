# Edmonds' matroid polytope theorem

The matroid independence polytope of any finite matroid is completely described by nonnegativity and the rank inequalities $x(S) \le r_M(S)$ for all subsets $S$, the base polytope adds $x(E) = r_M(E)$, and both inequality systems are totally dual integral.

Let $M = (E, \mathcal{I})$ be a matroid on a finite ground set $E$ with rank function $r_M : 2^E \to \mathbb{Z}_{\ge 0}$. Then:

1. (**Matroid independence polytope**)

$$
P(M) = \bigl\{ x \in \mathbb{R}_{\ge 0}^E : x(S) \le r_M(S) \text{ for all } S \subseteq E \bigr\}.
$$

2. (**Matroid base polytope**)

$$
B(M) = \bigl\{ x \in \mathbb{R}_{\ge 0}^E : x(S) \le r_M(S) \text{ for all } S \subseteq E,\; x(E) = r_M(E) \bigr\}.
$$

3. (**Total dual integrality**) Both linear systems in (1) and (2) are totally dual integral: for every integral weight vector $w \in \mathbb{Z}^E$, the greedy algorithm produces an optimal independent set (or base) together with an integral optimal dual solution supported on a nested chain of subsets, with $y_S \in \mathbb{Z}_{\ge 0}$ for all $S \subseteq E$ in the independence system (1) and with $y_S \in \mathbb{Z}_{\ge 0}$ for proper $S \subsetneq E$ and $y_E \in \mathbb{Z}$ unrestricted in sign for the equality constraint $x(E) = r_M(E)$ in the base system (2).

## Proof idea

Fix any real weight vector $w \in \mathbb{R}^E$. Order the positive-weight elements $w(e_1) \ge w(e_2) \ge \cdots \ge w(e_k) > 0$, let $S_i = \{e_1, \dots, e_i\}$ ($1 \le i \le k$) and $w(e_{k+1}) = 0$. Define the dual variables $y_{S_i} = w(e_i) - w(e_{i+1}) \ge 0$ ($1 \le i \le k$) and $y_S = 0$ otherwise. Then $y$ is dual feasible ($\sum_{S \ni e} y_S = \max(w(e), 0) \ge w(e)$) and integral whenever $w \in \mathbb{Z}^E$. By optimality of the matroid greedy algorithm, the greedy independent set $I^*$ satisfies $|I^* \cap S_i| = r_M(S_i)$ for every $i$, so

$$
w(I^*) = \sum_{i=1}^k \bigl(w(e_i) - w(e_{i+1})\bigr) |I^* \cap S_i| = \sum_{i=1}^k y_{S_i} r_M(S_i).
$$

Weak duality implies that $\chi^{I^*}$ maximizes $w^\top x$ over $\{x \ge 0 : x(S) \le r_M(S)\}$ and $y$ is an integral optimal dual solution, proving both TDI and the polytope description (1). Adding a sufficiently large integer constant $C$ to every coordinate of $w$ makes all weights positive (so the greedy solution is a base) and shifts the optimal dual variable $y_E$ by $C$ without changing $y_S$ for $S \subsetneq E$, yielding (2) with $y_E \in \mathbb{Z}$ unrestricted in sign.

## Depends on

- [Matroid independence polytope](matroid-independence-polytope.md)
- [Matroid polytope points obey rank inequalities](matroid-polytope-points-obey-rank-inequalities.md)
- [Matroid base polytope and the rank hyperplane](matroid-base-polytope-and-the-rank-hyperplane.md)
- [Totally dual integral system](../../../Geometry/convex-geometry/total-dual-integrality/is-tdi.md)

## Proof depends on

- [Optimality of the matroid greedy algorithm](../../../ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/matroid-greedy-optimal.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-programming/strong-linear-programming-duality.md)
- [Edmonds–Giles theorem](../../../Geometry/convex-geometry/total-dual-integrality/extreme-points-integral-of-is-tdi.md)

## Sources

- J. Edmonds, "Submodular functions, matroids, and certain polyhedra", in *Combinatorial Structures and Their Applications*, Gordon and Breach, 1970, 69–87 (reprinted in *Combinatorial Optimization — Eureka, You Shrink!*, LNCS 2570, Springer, 2003, 11–26), <https://doi.org/10.1007/3-540-36478-1_2>
- J. Edmonds, "Matroids and the greedy algorithm", *Mathematical Programming* 1 (1971), 127–136, <https://doi.org/10.1007/BF01584082>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, Ch. 40 (§40.2), <https://link.springer.com/book/9783540443896>
