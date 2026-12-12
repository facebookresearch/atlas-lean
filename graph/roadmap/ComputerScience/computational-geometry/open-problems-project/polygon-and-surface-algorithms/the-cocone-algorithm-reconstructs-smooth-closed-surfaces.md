# The Cocone algorithm reconstructs smooth closed surfaces up to homeomorphism

Let $S \subset \mathbb{R}^3$ be a smooth closed surface and let $P$ be an $\varepsilon$-sample of $S$, in the sense of [local feature size and ε-samples](local-feature-size-and-epsilon-samples.md). Write $d$ for the Euclidean distance, and assume, as Amenta, Choi, Dey and Leekha do (Section 2.2), that $P$ is in general position and that $S$ passes through no vertex of the Voronoi diagram of $P$.

- The *Voronoi cell* of $p \in P$ is $V_p = \{x \in \mathbb{R}^3 : d(x, p) \le d(x, q) \text{ for all } q \in P\}$; its vertices and edges are the vertices and edges of the Voronoi diagram of $P$.
- The *Delaunay triangulation* $\operatorname{Del} P$ consists of the simplices $\operatorname{conv}\{p_0, \dots, p_k\}$ with vertices $p_0, \dots, p_k \in P$ such that $V_{p_0} \cap \dots \cap V_{p_k} \ne \emptyset$.

The *Cocone algorithm* of Amenta, Choi, Dey and Leekha computes a set of triangles from $P$ alone, in three steps.

1. **Poles.** For each $p \in P$, the *positive pole* of $p$ is the vertex of $V_p$ farthest from $p$, and the *pole vector* of $p$ points from $p$ to it. If $V_p$ is unbounded, the positive pole is taken at infinity and the pole vector points in the average direction of the unbounded edges of $V_p$.
2. **Cocone triangles.** The *cocone* $C_p$ of $p$ is the complement of the double cone with apex $p$, axis the line through $p$ along the pole vector, and opening angle $3\pi/4$. A Voronoi edge is *marked* by $p$ if it is an edge of $V_p$ that meets $C_p$, that is, if it contains a point $y$ such that the segment from $p$ to $y$ makes an angle between $3\pi/8$ and $5\pi/8$, inclusive, with the pole vector. Each triangle of $\operatorname{Del} P$ is dual to an edge of the Voronoi diagram, which is an edge of the cells of its three vertices; the triangle is a *candidate triangle* if its dual edge is marked by all three of its vertices.
3. **Manifold extraction.** An edge is *sharp*, with respect to a set of triangles, if two triangles of the set that are consecutive in the cyclic order around the edge form an angle greater than $3\pi/2$, or if the edge lies in exactly one triangle of the set. Starting from the candidate triangles, the algorithm repeatedly deletes the triangles incident to sharp edges until no sharp edge remains, then walks over the adjacency graph of the remaining triangles and keeps the triangles on the outer boundary of their union. The output $N$ consists of these triangles with their edges and vertices.

**Theorem.** If $\varepsilon \le 0.06$, the output $N$ of the Cocone algorithm is a subcomplex of $\operatorname{Del} P$, and its underlying space $|N|$, the union of its triangles, is [homeomorphic](../../../../Topology/topological-spaces/homeomorphism.md) to $S$.

The Open Problems Project cites this result, in its conference version, as answering its problem 26 for smooth surfaces; the problem remains open for [surfaces with sharp edges and corners](reconstructing-surfaces-with-sharp-edges-and-corners.md).

## Remarks

**The source's claims beyond the statement above.** Dey's survey states the theorem with a geometric guarantee as well, and adds a stronger topological one: "For $\epsilon \le 0.06$, given a sample $P$ of a smooth closed surface $S \subset \mathbb{R}^3$, the Cocone algorithm computes a Delaunay subcomplex $N \subseteq \operatorname{Del} P$ where $|N|$ is Hausdorff $\epsilon$-close and is homeomorphic to $S$. Actually, the homeomorphism property can be strengthened to isotopy, a stronger topological equivalence condition." (Theorem 35.2.2 and the sentence after it, p. 924.) There, a set $X$ is Hausdorff $\epsilon$-close to $S$ if every point $y \in S$ has a point $x \in X$ with $d(x, y) \le \epsilon f(y)$, and every point $x \in X$ has a point $y \in S$ with $d(x, y) \le \epsilon f(y)$ (glossary, p. 921).

## Depends on

- [Local feature size and ε-samples of a surface](local-feature-size-and-epsilon-samples.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

- [The restricted Delaunay triangulation of a dense sample is homeomorphic to the surface](restricted-delaunay-triangulation-of-a-dense-sample.md)

## Sources

- T. K. Dey, "Curve and surface reconstruction", Chapter 35 of *Handbook of Discrete and Computational Geometry*, 3rd edition, J. E. Goodman, J. O'Rourke and C. D. Tóth (editors), CRC Press, 2017; read in the preliminary version dated July 19, 2017, <http://www.csun.edu/~ctoth/Handbook/chap35.pdf>: the glossary entries "Voronoi diagram" and "Delaunay triangulation" (p. 915), the definition of poles and pole vectors (p. 922), the description of the Cocone algorithm and of the properties of its candidate triangles, including that they contain all restricted Delaunay triangles (p. 923), Theorem 35.2.2 (p. 924), and the remark that the manifold extraction step iteratively prunes triangles (p. 928).
- N. Amenta, S. Choi, T. K. Dey and N. Leekha, "A simple algorithm for homeomorphic surface reconstruction", *Proceedings of the 16th Annual Symposium on Computational Geometry*, ACM, 2000, 213–222, <https://doi.org/10.1145/336154.336207>: Section 2.2 (general position of the sample, and a surface through no vertex of the Voronoi diagram), p. 215, Section 3 (co-cones with $\theta = \pi/8$, candidate triangles marked by all three Voronoi cells, and manifold extraction), pp. 215–216, and Theorem 1, the homeomorphism for $\epsilon \le 0.06$, p. 216, whose proof in this conference version uses an additional assumption on the extracted surface (Section 5, p. 219).
- *The Open Problems Project*, problem 26, "Reconstructing a surface from samples", <https://topp.openproblem.net/p26>: the partial result for smooth surfaces.
