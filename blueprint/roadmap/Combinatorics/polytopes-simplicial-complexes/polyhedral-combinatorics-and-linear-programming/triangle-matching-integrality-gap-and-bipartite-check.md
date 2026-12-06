# Matching polytope integrality gap on K_3 and bipartite integrality on C_4

On the triangle $K_3$, the point $(1/2, 1/2, 1/2)$ of the degree-1 fractional matching polytope has value $3/2$ while every integral matching has at most one edge, one odd-set cut recovers the exact integral matching polytope, and replacing $K_3$ by any bipartite graph such as $C_4$ removes the gap via total unimodularity.

Let $K_3$ be the complete graph on $V = \{0, 1, 2\}$ with edges $e_0 = \{0, 1\}$, $e_1 = \{1, 2\}$, $e_2 = \{0, 2\}$, and consider the degree-1 fractional matching LP

$$
\max\; x_0 + x_1 + x_2 \quad \text{subject to} \quad x_0 + x_2 \le 1,\; x_0 + x_1 \le 1,\; x_1 + x_2 \le 1,\; x \ge 0.
$$

1. (**Fractional point and integral maximum on $K_3$**) The point $x^* = (\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2})$ is feasible with objective value $\tfrac{3}{2}$, while every integral matching of $K_3$ has at most $1$ edge (any two edges share a vertex), attained by $(1, 0, 0)$, $(0, 1, 0)$, and $(0, 0, 1)$. The unsigned incidence matrix $M_{K_3}$ has $\det(M_{K_3}) = 2 \notin \{-1, 0, 1\}$.

2. (**Odd-set cut and exact recovery on $K_3$**) Edmonds' odd-set inequality for $U = V(K_3)$ ($|U| = 3$) is

$$
x(E(K_3)) = x_0 + x_1 + x_2 \le \left\lfloor \frac{3}{2} \right\rfloor = 1,
$$

which is also the Chvátal–Gomory cut obtained by weighting the three degree constraints by $u = (\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2})$ and rounding $\tfrac{3}{2}$ down to $1$. It strictly separates $x^* = (\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2})$ since $\tfrac{3}{2} > 1$, and intersecting $P_{\mathrm{deg}}(K_3)$ with $x_0 + x_1 + x_2 \le 1$ yields the simplex with vertices $(0,0,0)$, $(1,0,0)$, $(0,1,0)$, and $(0,0,1)$, which equals $P_{\mathrm{match}}(K_3)$, reducing the LP maximum to $1$.

3. (**Hypothesis-removal check: bipartite graphs and $C_4$**) Replace $K_3$ by any finite bipartite graph $G = (V, E)$. Its unsigned incidence matrix $M_G$ is totally unimodular (signing $+1$ on one bipartition side and $-1$ on the other satisfies Ghouila–Houri), so by the Hoffman–Kruskal theorem every extreme point of $P_{\mathrm{deg}}(G)$ is already integral without odd-set cuts, so the fractional LP and integral matching maxima coincide. Explicitly on the $4$-cycle $C_4$ with edges $e_0 = \{0,1\}$, $e_1 = \{1,2\}$, $e_2 = \{2,3\}$, $e_3 = \{3,0\}$, every square minor of $M_{C_4}$ lies in $\{-1, 0, 1\}$.

## Proof idea

Part (1) follows by direct substitution for feasibility and pigeonhole counting on three vertices for integral matchings. Part (2) follows directly from the inequality $x_0 + x_1 + x_2 \le 1$ with $x \ge 0$ (whose vertices are the origin and the three standard basis vectors) and matches Edmonds' matching polytope theorem. Part (3) invokes total unimodularity of bipartite incidence matrices and Hoffman–Kruskal; on $C_4$, the $4 \times 4$ incidence matrix has rank $3$ (alternating row sum zero) and all smaller minors in $\{-1, 0, 1\}$.

## Depends on

- [Fractional matching polytope and Balinski's half-integrality theorem](fractional-matching-polytope-and-half-integrality.md)
- [Edmonds' matching polytope theorem](../../../GraphTheory/matchings-and-flows/matching-polytope/matching-polytope-eq.md)
- [Chvátal–Gomory elementary closure and rank](chvatal-gomory-elementary-closure.md)
- [Total unimodularity of directed and bipartite incidence matrices](bipartite-and-directed-incidence-total-unimodularity.md)
- [Hoffman–Kruskal characterization of total unimodularity](hoffman-kruskal-characterization.md)

## Proof depends on

- [Edmonds' matching polytope theorem](../../../GraphTheory/matchings-and-flows/matching-polytope/matching-polytope-eq.md)
- [Total unimodularity of directed and bipartite incidence matrices](bipartite-and-directed-incidence-total-unimodularity.md)
- [Hoffman–Kruskal characterization of total unimodularity](hoffman-kruskal-characterization.md)
- [Correctness of branch and bound and validity of Chvátal–Gomory cuts](../../../Geometry/convex-geometry/integer-programming/branch-and-bound-and-chvatal-gomory-cuts.md)

## Expansion

Derived here, not stated in the sources:

- On $K_3$, summing the three degree inequalities gives $2(x_0 + x_1 + x_2) \le 3$ (dual certificate $y^* = (\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2})$, by [weak duality](../../../Geometry/convex-geometry/linear-programming/weak-linear-programming-duality.md)), so $\max_{x \in P_{\mathrm{deg}}(K_3)} (x_0 + x_1 + x_2) = \tfrac{3}{2}$ and the integrality gap is $\tfrac{3}{2} / 1 = \tfrac{3}{2}$. The five vertices of $P_{\mathrm{deg}}(K_3)$ are $(0,0,0)$, $(1,0,0)$, $(0,1,0)$, $(0,0,1)$, and $(\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2})$.
- On $C_4$, all seven vertices of $P_{\mathrm{deg}}(C_4)$ are integral matching vectors, and both the fractional and integral maxima equal $2$: the perfect matchings $(1,0,1,0)$ and $(0,1,0,1)$ attain the dual bound $2$ certified by the vertex-cover dual $y = (1, 0, 1, 0)$ (and also by $y = (\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2})$). The uniform vector $(\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2})$ is the midpoint of $(1,0,1,0)$ and $(0,1,0,1)$, hence not extreme.

## Sources

- J. Edmonds, "Maximum matching and a polyhedron with 0,1-vertices", *Journal of Research of the National Bureau of Standards* 69B (1965), 125–130, <https://doi.org/10.6028/jres.069B.013>
- A. J. Hoffman and J. B. Kruskal, "Integral boundary points of convex polyhedra", in *Linear Inequalities and Related Systems*, Annals of Mathematics Studies 38, Princeton University Press, 1956, 223–246, <https://doi.org/10.1515/9781400881987-014>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §18.1 and §25.2, <https://link.springer.com/book/9783540443896>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, §4.2 and §5.2, <https://doi.org/10.1007/978-3-319-11008-0>
