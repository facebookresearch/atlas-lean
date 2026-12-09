# Edmonds' matroid intersection polytope theorem

The intersection of the independence polytopes of two matroids on a common finite ground set equals the convex hull of their common independent sets, and the combined rank inequality system is totally dual integral.

Let $M_1 = (E, \mathcal{I}_1)$ and $M_2 = (E, \mathcal{I}_2)$ be two matroids on a finite ground set $E$, with rank functions $r_1, r_2 : 2^E \to \mathbb{Z}_{\ge 0}$. Then:

1. (**Matroid intersection polytope**)

$$
\operatorname{conv} \{ \chi^I : I \in \mathcal{I}_1 \cap \mathcal{I}_2 \} = P(M_1) \cap P(M_2) = \bigl\{ x \in \mathbb{R}_{\ge 0}^E : x(S) \le \min(r_1(S), r_2(S)) \text{ for all } S \subseteq E \bigr\}.
$$

2. (**Total dual integrality and weighted matroid intersection**) The combined system $x \ge 0$, $x(S) \le r_1(S)$ ($S \subseteq E$), $x(S) \le r_2(S)$ ($S \subseteq E$) is totally dual integral. Consequently, for every weight vector $w \in \mathbb{R}^E$ (respectively $w \in \mathbb{Z}^E$), there exists a weight splitting $w = w_1 + w_2$ (with $w_1, w_2 \in \mathbb{Z}^E$ when $w \in \mathbb{Z}^E$) such that

$$
\max_{I \in \mathcal{I}_1 \cap \mathcal{I}_2} w(I) = \max_{I_1 \in \mathcal{I}_1} w_1(I_1) + \max_{I_2 \in \mathcal{I}_2} w_2(I_2).
$$

Note that intersecting three matroid polytopes need not yield an integral polytope (three-matroid intersection already encodes directed Hamiltonian path; see Schrijver 2003, Ch. 41).

## Proof idea

Since $\mathcal{I}_1 \cap \mathcal{I}_2$ is hereditary, any element $e$ with $w_e < 0$ can be set to $0$ without changing the maximum, reducing arbitrary $w \in \mathbb{Z}^E$ to $w \in \mathbb{Z}_{\ge 0}^E$. Proceeding by induction on $|E|$ and $\sum_e w_e$ (or by the uncrossing proof of Edmonds 1970 / Frank 1981): let $y^{(1)}, y^{(2)} \ge 0$ be optimal dual variables for the combined system minimizing $\sum_S (y^{(1)}_S + y^{(2)}_S) |S|(|E| - |S|)$. Submodularity of $r_1$ and $r_2$ ensures both supports $\mathcal{C}_1 = \{ S : y^{(1)}_S > 0 \}$ and $\mathcal{C}_2 = \{ S : y^{(2)}_S > 0 \}$ are chains. The row-incidence matrix of two chains has consecutive ones on columns (it is a network/interval matrix) and is therefore totally unimodular, yielding an integral optimal dual $(y^{(1)}, y^{(2)})$ and hence TDI; Edmonds–Giles then forces $P(M_1) \cap P(M_2)$ to be integral.

## Depends on

- [Matroid independence polytope](matroid-independence-polytope.md)
- [Matroid polytope points obey rank inequalities](matroid-polytope-points-obey-rank-inequalities.md)
- [Matroid base polytope and the rank hyperplane](matroid-base-polytope-and-the-rank-hyperplane.md)
- [Edmonds' matroid intersection theorem](../matroid-intersection-theorem/edmonds-matroid-intersection.md)
- [Totally dual integral system](../../../Geometry/convex-geometry/total-dual-integrality/is-tdi.md)

## Proof depends on

- [Edmonds' matroid polytope theorem](edmonds-matroid-polytope-theorem.md)
- [Edmonds' matroid intersection theorem](../matroid-intersection-theorem/edmonds-matroid-intersection.md)
- [Edmonds–Giles theorem](../../../Geometry/convex-geometry/total-dual-integrality/extreme-points-integral-of-is-tdi.md)

## Sources

- J. Edmonds, "Submodular functions, matroids, and certain polyhedra", in *Combinatorial Structures and Their Applications*, Gordon and Breach, 1970, 69–87 (reprinted in *Combinatorial Optimization — Eureka, You Shrink!*, LNCS 2570, Springer, 2003, 11–26), <https://doi.org/10.1007/3-540-36478-1_2>
- A. Frank, "A weighted matroid intersection algorithm", *Journal of Algorithms* 2(4) (1981), 328–336, <https://doi.org/10.1016/0196-6774(81)90032-8>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, Ch. 41 (§41.4), <https://link.springer.com/book/9783540443896>
