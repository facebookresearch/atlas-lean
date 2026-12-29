# Metric ribbon graphs and the Strebel–Harer–Penner–Kontsevich orbicell decomposition

For $g \ge 0$ and $n \ge 1$ with $2g - 2 + n > 0$, Strebel differentials induce a canonical homeomorphism, also of orbifolds, between $\mathcal{M}_{g,n}(\mathbb{C}) \times \mathbb{R}_{>0}^n$ and the space $\operatorname{RG}^{\mathrm{met}}_{g,n}$ of [metric ribbon graphs](metric-ribbon-graphs.md) of genus $g$ with $n$ labeled boundary faces and vertex valence at least $3$.

Let $\mathcal{M}_{g,n}(\mathbb{C})$ be the moduli orbifold of compact Riemann surfaces $C$ of genus $g$ with $n$ distinct labeled points $p_1, \dots, p_n$, the space of complex points of the open substack of smooth curves in $\overline{\mathcal{M}}_{g,n}$.

**Theorem (Harer, Mumford, Penner, Strebel, Kontsevich).** For $(C; p_1, \dots, p_n)$ in $\mathcal{M}_{g,n}(\mathbb{C})$ and $(L_1, \dots, L_n) \in \mathbb{R}_{>0}^n$, the zeros and the critical horizontal trajectories of the [Strebel differential](strebel-differentials-with-given-perimeters.md) of $(C; p_1, \dots, p_n; L_1, \dots, L_n)$ form a metric ribbon graph of type $(g, n)$ with face perimeters $L_1, \dots, L_n$. This correspondence induces a homeomorphism

$$\mathcal{M}_{g,n}(\mathbb{C}) \times \mathbb{R}_{>0}^n \xrightarrow{\ \sim\ } \operatorname{RG}^{\mathrm{met}}_{g,n},$$

for the quotient topology of $\operatorname{RG}^{\mathrm{met}}_{g,n}$, in which the cells $\mathbb{R}_{>0}^{E(\Gamma)} / \operatorname{Aut}(\Gamma)$ are glued by contracting edges. It is a homeomorphism of orbifolds for the charts of $\operatorname{RG}^{\mathrm{met}}_{g,n}$ described below. So $\mathcal{M}_{g,n}(\mathbb{C}) \times \mathbb{R}_{>0}^n$ is decomposed into finitely many orbifold cells $\mathbb{R}_{>0}^{E(\Gamma)} / \operatorname{Aut}(\Gamma)$, one for each isomorphism class of ribbon graphs $\Gamma$ of type $(g, n)$; the cells of the largest dimension, $6g - 6 + 3n$, are those of the ribbon graphs with all vertices of valence $3$, which have $6g - 6 + 3n$ edges and $4g - 4 + 2n$ vertices.

**Orbifold charts.** Let $\Gamma$ be a ribbon graph of type $(g, n)$. An *expansion* of $\Gamma$ is a triple $(\tilde\Gamma, S, c)$ of a ribbon graph $\tilde\Gamma$ of type $(g, n)$, a set $S$ of edges of $\tilde\Gamma$ that contains no closed path and an isomorphism $c \colon \tilde\Gamma / S \to \Gamma$. An isomorphism $(\tilde\Gamma, S, c) \to (\tilde\Gamma', S', c')$ is an isomorphism $\tilde\Gamma \to \tilde\Gamma'$ that maps $S$ to $S'$ and is compatible with $c$ and $c'$. Let $X(\Gamma)$ be the set of the isomorphism classes of expansions of $\Gamma$ with a metric on $\tilde\Gamma$. It has the quotient topology of the disjoint union, over representatives of the isomorphism classes of expansions, of the sets of all $\ell \in \mathbb{R}_{\ge 0}^{E(\tilde\Gamma)}$ with $\ell_e > 0$ for $e \notin S$, for the map that contracts the edges of length $0$. The group $\operatorname{Aut}(\Gamma)$ acts on $X(\Gamma)$ by changing $c$, and the expansions with $S = \emptyset$ form a subset $\mathbb{R}_{>0}^{E(\Gamma)}$ of $X(\Gamma)$. Forgetting $S$ and $c$ gives a map $X(\Gamma) \to \operatorname{RG}^{\mathrm{met}}_{g,n}$.

The space $X(\Gamma)$ is a manifold of dimension $6g - 6 + 3n$, and every $\ell \in \mathbb{R}_{>0}^{E(\Gamma)}$ has arbitrarily small open neighbourhoods $U$ in $X(\Gamma)$ that are stable under $\operatorname{Aut}(\Gamma, \ell)$ and for which $U / \operatorname{Aut}(\Gamma, \ell) \to \operatorname{RG}^{\mathrm{met}}_{g,n}$ is a homeomorphism onto an open subset. These $U$ with the groups $\operatorname{Aut}(\Gamma, \ell)$ are the charts. That the homeomorphism above is one of orbifolds means that near every point it lifts to a homeomorphism from an orbifold chart of $\mathcal{M}_{g,n}(\mathbb{C}) \times \mathbb{R}_{>0}^n$ to such a $U$, which is equivariant for the isomorphism between the automorphism group of $(C; p_1, \dots, p_n)$ and that of its metric ribbon graph.

## Depends on

- [Coinduced topology and the quotient topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Metric ribbon graphs of type (g, n) and their space](metric-ribbon-graphs.md)
- [Strebel's theorem on quadratic differentials with given perimeters](strebel-differentials-with-given-perimeters.md)
- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/deligne-mumford-stack-of-stable-curves.md)
- [Genus of a compact Riemann surface](../../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)

## Proof depends on

- [Strebel differentials correspond to metric ribbon graphs](strebel-differentials-correspond-to-metric-ribbon-graphs.md), for the bijection and the automorphism groups
- [Numbers of edges and vertices of a ribbon graph](edge-counts-of-ribbon-graphs.md), for the dimensions of the cells
- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/deligne-mumford-stack-of-stable-curves.md)

## Expansion

The bijection on isomorphism classes, with the automorphism groups, and the numbers of edges have pages of their own, linked above. What remains is the comparison of the topologies and of the orbifold structures. A good expansion has pages for:

- the orbifold charts of $\operatorname{RG}^{\mathrm{met}}_{g,n}$ (compare Mulase and Penkava 1998, §3, Definition 3.2 and Theorems 3.3–3.5, pp. 889–893): that $X(\Gamma)$ is a manifold, the product of $\mathbb{R}_{>0}^{E(\Gamma)}$ and, for each vertex of valence $k$, a space of planar metric trees with $k$ leaves, of dimension $k - 3$; and that small neighbourhoods in $X(\Gamma)$ give neighbourhoods in $\operatorname{RG}^{\mathrm{met}}_{g,n}$;
- the continuity of the bijection and of its inverse (Harer 1986; Kontsevich 1992, §2.1), for instance on Teichmüller space, where the map from marked metric ribbon graphs is a continuous bijection between manifolds of the same dimension.

The page on [Kontsevich's combinatorial formula](kontsevich-combinatorial-psi-class-formula.md) also needs Kontsevich's compactification of $\operatorname{RG}^{\mathrm{met}}_{g,n}$ and a comparison map to it from $\overline{\mathcal{M}}_{g,n} \times \mathbb{R}_{>0}^n$ (Kontsevich 1992, §2.2; Looijenga 1993). It is not part of the theorem above and should get a page of its own, which first settles from these sources which parts of a stable curve the map collapses when all perimeters are positive.

## Sources

- K. Strebel, *Quadratic Differentials*, Ergebnisse der Mathematik und ihrer Grenzgebiete 5, Springer, 1984, Chapter VI, Theorem 23.5, pp. 135–146, [https://doi.org/10.1007/978-3-662-02414-0](https://doi.org/10.1007/978-3-662-02414-0).
- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §2, Theorem 2.2, pp. 5–10, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526).
- M. Mulase and M. Penkava, *Ribbon graphs, quadratic differentials on Riemann surfaces, and algebraic curves defined over $\overline{\mathbb{Q}}$*, Asian J. Math. 2 (1998), 875–920, §3, Definition 3.2 and Theorems 3.3–3.5, pp. 889–893, for the orbifold charts, and §4–§5 for the Strebel differentials and the bijection, [https://doi.org/10.4310/AJM.1998.v2.n4.a11](https://doi.org/10.4310/AJM.1998.v2.n4.a11).
