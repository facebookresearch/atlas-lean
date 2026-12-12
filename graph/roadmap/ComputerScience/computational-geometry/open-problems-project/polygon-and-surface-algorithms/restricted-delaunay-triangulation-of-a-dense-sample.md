# The restricted Delaunay triangulation of a dense sample is homeomorphic to the surface

Let $S \subset \mathbb{R}^3$ be a smooth closed surface and let $P$ be an $\varepsilon$-sample of $S$, in the sense of [local feature size and ε-samples](local-feature-size-and-epsilon-samples.md). Write $d$ for the Euclidean distance.

- The *Voronoi cell* of $p \in P$ is $V_p = \{x \in \mathbb{R}^3 : d(x, p) \le d(x, q) \text{ for all } q \in P\}$.
- The *Delaunay triangulation* $\operatorname{Del} P$ consists of the simplices $\operatorname{conv}\{p_0, \dots, p_k\}$ with vertices $p_0, \dots, p_k \in P$ such that $V_{p_0} \cap \dots \cap V_{p_k} \ne \emptyset$.
- The *restricted Delaunay triangulation* $\operatorname{Del} P|_S$ consists of the simplices $\operatorname{conv}\{p_0, \dots, p_k\}$ of $\operatorname{Del} P$ such that $V_{p_0} \cap \dots \cap V_{p_k} \cap S \ne \emptyset$.
- For a set $K$ of simplices, its *underlying space* $|K|$ is the union of its simplices.

Following Amenta, Choi, Dey and Leekha (Section 2.2), assume that $P$ is in general position and that $S$ passes through no vertex of the Voronoi diagram of $P$; the survey cited below does not restate these assumptions.

**Theorem.** If $\varepsilon \le 0.06$, then $|\operatorname{Del} P|_S|$ is [homeomorphic](../../../../Topology/topological-spaces/homeomorphism.md) to $S$.

The survey presents this as the combination of a theorem of Edelsbrunner and Shah, which gives the homeomorphism when the intersection of $S$ with every face of the Voronoi diagram of $P$ satisfies the closed ball property, with the result of Amenta and Bern that every $\varepsilon$-sample with $\varepsilon \le 0.06$ has this property. The restricted Delaunay triangulation cannot be computed from $P$ alone, since it depends on $S$.

## Remarks

**The source's claims beyond the statement above.** Amenta and Bern state the result with a larger constant. In their notation $W$ is the surface and $S$ the sample, an $r$-sample is an $\varepsilon$-sample with $\varepsilon = r$, and a good triangle is a triangle with vertices in the sample that is dual to a vertex of the restricted Voronoi diagram: "Theorem 2. If $S$ is an $r$-sample of $W$ for $r \le 0.1$, then the good triangles form a polyhedron homeomorphic to $W$." (Amenta and Bern, p. 486).

## Depends on

- [Local feature size and ε-samples of a surface](local-feature-size-and-epsilon-samples.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

None.

## Sources

- T. K. Dey, "Curve and surface reconstruction", Chapter 35 of *Handbook of Discrete and Computational Geometry*, 3rd edition, J. E. Goodman, J. O'Rourke and C. D. Tóth (editors), CRC Press, 2017; read in the preliminary version dated July 19, 2017, <http://www.csun.edu/~ctoth/Handbook/chap35.pdf>: the glossary entries "Voronoi diagram" and "Delaunay triangulation" (p. 915) and "Restricted Voronoi" and "Restricted Delaunay" (p. 921), and the paragraph on the closed ball property before Theorem 35.2.1 (p. 923).
- N. Amenta and M. Bern, "Surface reconstruction by Voronoi filtering", *Discrete & Computational Geometry* 22 (1999), 481–504, <https://doi.org/10.1007/PL00009475>: the definition of good triangles and Theorem 2, p. 486, and its proof, pp. 492–494.
- N. Amenta, S. Choi, T. K. Dey and N. Leekha, "A simple algorithm for homeomorphic surface reconstruction", *Proceedings of the 16th Annual Symposium on Computational Geometry*, ACM, 2000, 213–222, <https://doi.org/10.1145/336154.336207>: Section 2.2 (general position of the sample), p. 215.
