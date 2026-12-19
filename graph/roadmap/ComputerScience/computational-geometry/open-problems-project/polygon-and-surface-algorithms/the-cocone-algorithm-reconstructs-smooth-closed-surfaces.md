# The Cocone algorithm reconstructs smooth closed surfaces up to homeomorphism

Let $S \subset \mathbb{R}^3$ be a smooth closed surface and let $P$ be an $\varepsilon$-sample of $S$, in the sense of [local feature size and ε-samples](local-feature-size-and-epsilon-samples.md). Following Amenta, Choi, Dey and Leekha (Section 2.2), assume that $P$ is in general position and that $S$ passes through no vertex of the Voronoi diagram of $P$, in the sense of [the Voronoi diagram, Delaunay triangulation and restricted Delaunay triangulation in three-space](voronoi-diagram-and-restricted-delaunay-triangulation-in-three-space.md), where the Voronoi cells $V_p$, their vertices and edges, and $\operatorname{Del} P$ are defined.

The *Cocone algorithm* of Amenta, Choi, Dey and Leekha computes a set of triangles from $P$ alone, in three steps.

1. **Poles.** For each $p \in P$, the *positive pole* of $p$ is the vertex of $V_p$ farthest from $p$, and the *pole vector* of $p$ points from $p$ to it. If $V_p$ is unbounded, the positive pole is taken at infinity and the pole vector points in the average direction of the unbounded edges of $V_p$.
2. **Cocone triangles.** The *cocone* $C_p$ of $p$ is the complement of the double cone with apex $p$, axis the line through $p$ along the pole vector, and opening angle $3\pi/4$. A Voronoi edge is *marked* by $p$ if it is an edge of $V_p$ that meets $C_p$, that is, if it contains a point $y$ such that the segment from $p$ to $y$ makes an angle between $3\pi/8$ and $5\pi/8$, inclusive, with the pole vector. Each triangle of $\operatorname{Del} P$ is dual to an edge of the Voronoi diagram, which is an edge of the cells of its three vertices; the triangle is a *candidate triangle* if its dual edge is marked by all three of its vertices.
3. **Manifold extraction.** An edge is *sharp*, with respect to a set of triangles, if two triangles of the set that are consecutive in the cyclic order around the edge form an angle greater than $3\pi/2$, or if the edge lies in exactly one triangle of the set. Starting from the candidate triangles, the algorithm repeatedly deletes the triangles incident to sharp edges until no sharp edge remains, then walks over the adjacency graph of the remaining triangles and keeps the triangles on the outer boundary of their union. The output $N$ consists of these triangles with their edges and vertices.

**Theorem.** If $\varepsilon \le 0.06$, the output $N$ of the Cocone algorithm is a subcomplex of $\operatorname{Del} P$, and its underlying space $|N|$, the union of its triangles, is [homeomorphic](../../../../Topology/topological-spaces/homeomorphism.md) to $S$.

## Remarks

The source's claims beyond the statement above. Dey's survey: "For $\epsilon \le 0.06$, given a sample $P$ of a smooth closed surface $S \subset \mathbb{R}^3$, the Cocone algorithm computes a Delaunay subcomplex $N \subseteq \operatorname{Del} P$ where $|N|$ is Hausdorff $\epsilon$-close and is homeomorphic to $S$. Actually, the homeomorphism property can be strengthened to isotopy, a stronger topological equivalence condition." (Theorem 35.2.2 and the sentence after it, p. 924.) "Hausdorff $\epsilon$-close: A subset $X \subset \mathbb{R}^3$ is Hausdorff $\epsilon$-close to a surface $S \subset \mathbb{R}^3$ if every point $y \in S$ has a point $x \in X$ with $d(x, y) \le \epsilon f(y)$, and similarly every point $x \in X$ has a point $y \in S$ with $d(x, y) \le \epsilon f(y)$." (Glossary, p. 921.) For surfaces with sharp edges and corners see [Reconstructing surfaces with sharp edges and corners from samples](reconstructing-surfaces-with-sharp-edges-and-corners.md).

## Depends on

- [Local feature size and ε-samples of a surface](local-feature-size-and-epsilon-samples.md)
- [Voronoi diagram, Delaunay triangulation and restricted Delaunay triangulation in three-space](voronoi-diagram-and-restricted-delaunay-triangulation-in-three-space.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

- [The restricted Delaunay triangulation of a dense sample is homeomorphic to the surface](restricted-delaunay-triangulation-of-a-dense-sample.md)

## Expansion

This page becomes ready once:

- Proof prerequisite: the candidate triangles include every triangle of $\operatorname{Del} P|_S$, each candidate triangle $pqr$ has circumradius $O(\varepsilon) \min\{f(p), f(q), f(r)\}$, and its normal makes an angle $O(\varepsilon)$, up to orientation, with the normal to $S$ at each of $p$, $q$ and $r$ (Dey's survey, properties (i)–(iii), p. 923), which is not yet stated.
- Proof prerequisite: from a set of triangles with these three properties, the manifold extraction step extracts a piecewise-linear surface homeomorphic to $S$ (Dey's survey, p. 923), which is not yet stated.

## Sources

- T. K. Dey, "Curve and surface reconstruction", Chapter 35 of *Handbook of Discrete and Computational Geometry*, 3rd edition, J. E. Goodman, J. O'Rourke and C. D. Tóth (editors), CRC Press, 2017; read in the preliminary version dated July 19, 2017, <http://www.csun.edu/~ctoth/Handbook/chap35.pdf>: the definition of poles and pole vectors (p. 922), the description of the Cocone algorithm and of the properties of its candidate triangles, including that they contain all restricted Delaunay triangles (p. 923), Theorem 35.2.2 (p. 924), and the remark that the manifold extraction step iteratively prunes triangles (p. 928).
- N. Amenta, S. Choi, T. K. Dey and N. Leekha, "A simple algorithm for homeomorphic surface reconstruction", *Proceedings of the 16th Annual Symposium on Computational Geometry*, ACM, 2000, 213–222, <https://doi.org/10.1145/336154.336207>: Section 2.2 (general position of the sample, and a surface through no vertex of the Voronoi diagram), p. 215, Section 3 (co-cones with $\theta = \pi/8$, candidate triangles marked by all three Voronoi cells, and manifold extraction), pp. 215–216, and Theorem 1, the homeomorphism for $\epsilon \le 0.06$, p. 216.
