# Strebel differentials correspond to metric ribbon graphs

Let $g \ge 0$ and $n \ge 1$ be integers with $2g - 2 + n > 0$. Consider the triples $(C; p; L)$ of a compact Riemann surface $C$ of [genus](../../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md) $g$, an $n$-tuple $p = (p_1, \dots, p_n)$ of distinct points of $C$ and an $n$-tuple $L = (L_1, \dots, L_n)$ of positive real numbers. An isomorphism $(C; p; L) \to (C'; p'; L')$ is an isomorphism $C \to C'$ of Riemann surfaces that maps $p_i$ to $p'_i$ for every $i$, and there is one only if $L = L'$. Let $q$ be the [Strebel differential](strebel-differentials-with-given-perimeters.md) of $(C; p; L)$, with the set $K$ and the discs $D_i$ of that page.

1. $K$ is a connected finite graph in $C$, whose vertices are the zeros of $q$ and whose edges are the critical horizontal trajectories. With the cyclic orders at the vertices given by the orientation of $C$, the label $i$ on the face along the boundary of $D_i$, and the lengths of the edges for $|q|^{1/2}$, it is a [metric ribbon graph](metric-ribbon-graphs.md) $\Gamma(C; p; L)$ of type $(g, n)$ with perimeters $L_1, \dots, L_n$. A zero of $q$ of order $k$ is a vertex of valence $k + 2$.
2. Every metric ribbon graph of type $(g, n)$ is isomorphic to $\Gamma(C; p; L)$ for some triple $(C; p; L)$, in which $L$ is the tuple of its perimeters.
3. Every isomorphism $(C; p; L) \to (C'; p'; L')$ maps $K$ to $K'$ and gives an isomorphism $\Gamma(C; p; L) \to \Gamma(C'; p'; L')$ of metric ribbon graphs. Every isomorphism between these metric ribbon graphs comes from exactly one isomorphism of the triples.

So $(C; p; L) \mapsto \Gamma(C; p; L)$ is a bijection between the isomorphism classes of triples and those of metric ribbon graphs of type $(g, n)$, and the automorphism group of $(C; p)$ is isomorphic to that of the metric ribbon graph $\Gamma(C; p; L)$, for every $L$.

## Depends on

- [Strebel's theorem on quadratic differentials with given perimeters](strebel-differentials-with-given-perimeters.md)
- [Metric ribbon graphs of type (g, n) and their space](metric-ribbon-graphs.md)
- [Genus of a compact Riemann surface](../../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)

## Proof depends on

- [Strebel's theorem on quadratic differentials with given perimeters](strebel-differentials-with-given-perimeters.md), whose uniqueness part is used in items 2 and 3
- [Ribbon graphs, line fields, and graded marked surfaces](../../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/computable-homological-mirror-symmetry/ribbon-graphs-and-graded-marked-surfaces.md), item 1, for the comparison of the boundaries of the discs with the cycles of the face permutation
- [Riemann's theorem on removable singularities](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md), for the zeros and the marked points in item 3
- [CW complexes](../../../../../Topology/algebraic-topology/homotopy-theory/cw-complex.md), for the surface as a union of the vertices, the edges and the discs
- [Cellular chains compute singular homology](../../../../../Topology/algebraic-topology/homology-cohomology/cellular-homology.md), for the Euler characteristic $|V| - |E| + n$ in items 1 and 2
- [Genus of a compact Riemann surface](../../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md), for the Euler characteristic $2 - 2g$

## Expansion

First compare the three items with the cited sections. A good expansion has pages for the local form $w^k dw^2$ of $q$ at a zero, for the half-cylinders $D_i \setminus \{p_i\}$, for the finiteness of the graph $K$, for the surface with the quadratic differential $dz^2$ made from half-strips $[0, \ell_e] \times [0, \infty)$ glued along a metric ribbon graph, and for the uniqueness in item 3.

## Sources

- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §2, Theorem 2.2, pp. 5–10, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526), for the bijection.
- M. Mulase and M. Penkava, *Ribbon graphs, quadratic differentials on Riemann surfaces, and algebraic curves defined over $\overline{\mathbb{Q}}$*, Asian J. Math. 2 (1998), §4–§5, pp. 875–920, [https://doi.org/10.4310/AJM.1998.v2.n4.a11](https://doi.org/10.4310/AJM.1998.v2.n4.a11), for the surface made from strips.
- The statement in this form and its proof are derived here.
