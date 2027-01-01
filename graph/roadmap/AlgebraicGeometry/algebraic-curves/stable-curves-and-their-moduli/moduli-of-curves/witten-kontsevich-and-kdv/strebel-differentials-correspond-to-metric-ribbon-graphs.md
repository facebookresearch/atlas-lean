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

## Proof sketch

**Critical graph and perimeters (item 1).** Corollary 4.3 of Mulase and Penkava gives the cell decomposition with zeros as vertices, noncompact trajectories as edges, and the regions swept out by compact trajectories around the poles as faces after filling the punctures. Attaching a face disk along its connected boundary cannot join distinct components of the graph, so the graph is connected because $C$ is connected. The local model at a zero of order $m$ has $m+2$ outgoing horizontal rays, giving the vertex valence and its cyclic order (Example 4.2, p. 899). Equation (4.9) assigns a positive length to each edge. Equation (4.10) identifies the length of a compact trajectory in the face with the sum along the boundary polygon; a repeated edge contributes once for each occurrence.

**Reconstruction (item 2).** Let $\Gamma$ be a metric ribbon graph of type $(g,n)$, with edge lengths $\ell_e$. Orient each edge $e$ and represent it by the real interval $(0,\ell_e)$ in the strip $0<\operatorname{Re}z<\ell_e$. On each strip the reconstructed differential $q$ is given by $(dz)^2$. Reversing the orientation replaces $z$ by $\ell_e-z$ and preserves the differential. At a vertex of valence $m$, let $z_j$ be the outgoing strip coordinate for half-edge $j$, numbered in cyclic order from $1$ to $m$. Use the coordinate $w=e^{2\pi i(j-1)/m}z_j^{2/m}$, with the power positive on the positive real axis. The vertex chart has differential $\frac{m^2}{4}w^{m-2}(dw)^2$, so the vertex becomes a zero of order $m-2$ (equations (5.4)–(5.5)).

For one boundary cycle, read its $h$ edge occurrences in boundary order, with lengths $b_1,\ldots,b_h$. Set $s_0=0$, $s_k=b_1+\cdots+b_k$ for $1\le k\le h$, and $P=s_h$. Orient the strip coordinate $z_k$ along the $k$th occurrence, so that the incident half-strip lies above the real axis. The coordinates glue around the face by

$$
 u=\exp\!\left(\frac{2\pi i}{P}(s_{k-1}+z_k)\right),
 \qquad q=-\frac{P^2}{4\pi^2}\left(\frac{du}{u}\right)^2.
$$

Filling the center $u=0$ adds a marked double pole. Circles about that center have $q$-length $P$ (equations (5.6)–(5.8)). Both sides of every strip are used by the face gluings. The strips, vertex charts, and filled face disks form the compact surface in equation (5.9): topologically this caps the boundary circles of the connected oriented thickening, so the surface is connected of genus $g$ and the distinct disk centers inherit the order of the boundary labels. The real strip segments recover exactly the edges with their original lengths and cyclic orders.

## Expansion

For the critical graph and strip construction above, supply the local normal form at a zero, the half-cylinder description of each punctured disc and the finiteness argument for $K$. For item 3, prove that an isomorphism of the metric ribbon graphs extends uniquely across the zeros and marked points.

## Sources

- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §2, Theorem 2.2, pp. 5–10, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526), for the bijection.
- M. Mulase and M. Penkava, *Ribbon graphs, quadratic differentials on Riemann surfaces, and algebraic curves defined over $\overline{\mathbb{Q}}$*, Asian J. Math. 2 (1998), §4–§5, pp. 875–920, [https://doi.org/10.4310/AJM.1998.v2.n4.a11](https://doi.org/10.4310/AJM.1998.v2.n4.a11), for the surface made from strips.
  For item 1 see §4, Example 4.2, equations (4.9)–(4.10) and Corollary 4.3 with the following paragraph, pp. 899–901; for item 2 see §5, Theorem 5.1, Step 1, equations (5.4)–(5.9), pp. 908–910.
- The statement in this form and its proof are derived here.
