# Sliver exudation

If the Delaunay triangulation of a periodic point set in space has bounded radius-edge ratio, small vertex weights can be chosen so that the weighted Delaunay triangulation contains no sliver: every tetrahedron has volume at least a fixed constant times the cube of its shortest edge.

**Theorem (Cheng, Dey, Edelsbrunner, Facello and Teng, 2000).** Let $S_0 \subset [0,1)^3$ be a nonempty finite set and $S = S_0 + \mathbb{Z}^3$ the periodic set it generates; as in the source, degeneracies are excluded, in the sense that $\mathrm{Del}\,S$ and every weighted Delaunay complex considered below is a simplicial complex: no five (weighted) points of $S$ have a common orthogonal sphere that is empty. Ordinary general position (no five cospherical points of $S$) is impossible for a periodic set, since the eight translates $p + \{0,1\}^3$ of a point lie on one sphere; the condition here only concerns empty spheres, and the weights chosen below avoid the finitely many further degenerate values per point. For $p \in S$ let $N(p)$ be the distance from $p$ to the nearest other point of $S$. For a tetrahedron $pqrs$ let $X$ be its circumradius, $L$ the length of its shortest edge, $V$ its volume, and $\sigma(pqrs) = V/L^3$. Fix constants $\rho_0 > 0$ and $\omega_0 \in (0, 1/2)$, and assume that every tetrahedron of the Delaunay triangulation $\mathrm{Del}\,S$ satisfies $X/L \le \rho_0$. A weight assignment $w : S \to \mathbb{R}$ has the *weight property* $[\omega_0]$ if

$$
0 \le w(p) \le \omega_0^2\, N(p)^2 \quad \text{for every } p \in S .
$$

The weighted Delaunay triangulation $\mathrm{Del}\,\hat S$ of the spheres $\hat p = (p, w(p))$ consists of the tetrahedra whose common orthogonal sphere is empty (no sphere $\hat x$ of the set has negative weighted distance $\|x - z\|^2 - w(x) - Z^2$ to it, $(z, Z^2)$ being the orthosphere) and their faces. Then there are a constant $\sigma_0 > 0$, depending only on $\rho_0$ and $\omega_0$, and a weight assignment with the weight property $[\omega_0]$ such that $\sigma(pqrs) > \sigma_0$ for every tetrahedron $pqrs$ of $\mathrm{Del}\,\hat S$.

The guarantee is on the normalized volume $\sigma = V/L^3$, which a sliver (four nearly coplanar vertices with no short edge) violates although its radius-edge ratio is small. The source also shows that for every weight assignment with the weight property every tetrahedron of $\mathrm{Del}\,\hat S$ has orthoradius at most $\rho_1 L$, with $\rho_1$ depending only on $\rho_0$ and $\omega_0$. Periodicity removes boundary effects; it is part of the hypothesis.

## Expansion

Let $K$ be the set of all tetrahedra occurring in $\mathrm{Del}\,\hat S$ for some weight assignment with the weight property. The ratio hypothesis gives, uniformly over such assignments, a bound on the ratio of lengths of edges of $K$ at each vertex and hence a constant $\delta_0$ bounding the number of edges of $K$ at a vertex, so fewer than $\delta_0^3$ tetrahedra of $K$ contain a given vertex $p$. Fix the weights of all points other than $p$ and vary $w(p)$ in $W(p) = [0, \omega_0^2 N(p)^2]$. For a tetrahedron $pqrs$, the signed height $H$ of its orthocentre above the plane of $qrs$ satisfies $H = H(0) - w(p)/(2D)$, $D$ the distance of $p$ from that plane, and $pqrs$ can belong to the weighted Delaunay triangulation only if $|H| \le c_{12} L$. Since $D/Y$ is linearly related to $\sigma$ ($Y$ the circumradius of $qrs$), the weights of $p$ admitting a given sliver form an interval of length at most $c\,\sigma\,Y^2$. Summing over the fewer than $\delta_0^3$ candidate tetrahedra shows that for $\sigma_0$ small enough these intervals do not cover $W(p)$.

The weights are then assigned one point at a time, each starting at $0$ and only increasing. Raising the weight of a point $p$ can only make the emptiness test harder for a tetrahedron not incident to $p$, while it can change the admissible weights of tetrahedra incident to $p$ in either direction. The invariant is therefore attached to the *last processed vertex* of each tetrahedron: when $p$ is processed, choose $w(p)$ outside all bad intervals computed with the current weights; every sliver whose last processed vertex is $p$ has, at that moment, all its other vertices at their final weights, so it is excluded from the current weighted Delaunay triangulation. All later steps raise weights of points that are not vertices of that tetrahedron, which can only make its orthosphere test harder, so it is never readmitted. Since every tetrahedron of the final triangulation has a last processed vertex, the final triangulation has no sliver.

Periodic version. The weights must be periodic, so the whole orbit $p + \mathbb{Z}^3$ receives the same weight at once, and a tetrahedron could have two vertices in the same orbit. To avoid this, view $S$ as periodic with respect to the coarser lattice $k\mathbb{Z}^3$, with representatives $S_0 + \{0, \dots, k-1\}^3$, choosing $k$ larger than the maximal diameter of the tetrahedra of $K$ (finite by periodicity and the uniform edge-length bound). Then distinct vertices of a tetrahedron of $K$ lie in distinct $k\mathbb{Z}^3$-orbits, raising the weight of one orbit affects each tetrahedron through at most one vertex, the bad intervals of a tetrahedron incident to $p + v$ are those of its translate incident to $p$, and the argument above applies orbit by orbit, processing the representatives one at a time. The source also gives an $O(n \log n)$ algorithm.

Key unstated prerequisites needed before this node is ready for formalization:

- Weighted points, orthogonal spheres and weighted Delaunay (regular) triangulations
- Consequences of a radius-edge bound: bounded edge-length variation and bounded vertex degree, uniformly over small weights
- Linear relations between the height-to-circumradius ratio $D/Y$ and the normalized volume $\sigma$
- Monotonicity of a weighted Delaunay triangulation under increasing one weight

## Depends on

- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)
- [Power diagram](../../voronoi-diagrams/power-diagram.md)

## Proof depends on

- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)
- [Power diagram](../../voronoi-diagrams/power-diagram.md)

## Sources

- S.-W. Cheng, T. K. Dey, H. Edelsbrunner, M. A. Facello and S.-H. Teng, "Sliver exudation", *Journal of the ACM* 47(5) (2000), 883–904, [https://doi.org/10.1145/355483.355487](https://doi.org/10.1145/355483.355487) (the Sliver Theorem (Section 6) with the weight property and the measure $\sigma = V/L^3$ (Sections 4–5); Section 7 for the order of weight assignment).
