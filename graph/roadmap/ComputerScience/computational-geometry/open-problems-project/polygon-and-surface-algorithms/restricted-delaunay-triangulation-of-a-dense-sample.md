# The restricted Delaunay triangulation of a dense sample is homeomorphic to the surface

Let $S \subset \mathbb{R}^3$ be a smooth closed surface and let $P$ be an $\varepsilon$-sample of $S$, in the sense of [local feature size and ε-samples](local-feature-size-and-epsilon-samples.md). Following Amenta, Choi, Dey and Leekha (Section 2.2), assume that $P$ is in general position and that $S$ passes through no vertex of the Voronoi diagram of $P$, in the sense of [the Voronoi diagram, Delaunay triangulation and restricted Delaunay triangulation in three-space](voronoi-diagram-and-restricted-delaunay-triangulation-in-three-space.md), where $\operatorname{Del} P|_S$ and the underlying space $|\cdot|$ are defined.

**Theorem.** If $\varepsilon \le 0.06$, then $|\operatorname{Del} P|_S|$ is [homeomorphic](../../../../Topology/topological-spaces/homeomorphism.md) to $S$.

## Remarks

The source's claims beyond the statement above. Amenta and Bern: "Theorem 2. If $S$ is an $r$-sample of $W$ for $r \le 0.1$, then the good triangles form a polyhedron homeomorphic to $W$." (p. 486) Amenta and Bern write $W$ for the surface and $S$ for the sample; an $r$-sample is an $\varepsilon$-sample with $\varepsilon = r$ (Definition 3), and their good triangles, the triangles dual to vertices of the restricted Voronoi diagram (p. 486), are the triangles of $\operatorname{Del} P|_S$.

## Depends on

- [Local feature size and ε-samples of a surface](local-feature-size-and-epsilon-samples.md)
- [Voronoi diagram, Delaunay triangulation and restricted Delaunay triangulation in three-space](voronoi-diagram-and-restricted-delaunay-triangulation-in-three-space.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)

## Expansion

This page becomes ready once:

- Proof prerequisite: the closed ball theorem of H. Edelsbrunner and N. R. Shah, "Triangulating topological spaces", *Int. J. Comput. Geom. Appl.* 7 (1997), 365–378: if $P$ is non-degenerate, that is, no configuration that vanishes under a slight perturbation of the points occurs (for example, no five points of $P$ are cospherical; Section 2), if every face $F$ of the Voronoi diagram of $P$ meets $S$ generically, that is, $S \cap F$ is empty or has the right dimension ($k - 1$ when $F$ has dimension $k$) and $S \cap \operatorname{int} F = \operatorname{int}(S \cap F)$ (Section 3, and the generic intersection property, p. 288), and if $P$ has the closed ball property for $S$, then $|\operatorname{Del} P|_S|$ is homeomorphic to $S$. It was read in the conference version, *Proceedings of the 10th Annual Symposium on Computational Geometry*, ACM, 1994, 285–292, Theorem 4.3, p. 289, with the closed ball property defined on p. 288; the theorem number in the journal version is still to be read.
- Proof prerequisite: every $\varepsilon$-sample of a smooth closed surface $S$ with $\varepsilon \le 0.1$ has the closed ball property, that is, the closure of each face of dimension $k = 1, 2, 3$ of the Voronoi diagram of $P$ meets $S$ in the empty set or in a closed topological ball of dimension $k - 1$ (Amenta and Bern, proof of Theorem 2, pp. 492–494). Dey's survey states this for $\varepsilon \le 0.06$ (p. 923).
- Proof prerequisite: Edelsbrunner and Shah's theorem above holds for samples in the general position assumed above, without their non-degeneracy condition, and for $\varepsilon \le 0.06$ every face of the Voronoi diagram of $P$ meets $S$ generically, in their sense; neither is yet stated.

## Proof outline

The survey presents this as the combination of a theorem of Edelsbrunner and Shah, which gives the homeomorphism when the intersection of $S$ with every face of the Voronoi diagram of $P$ satisfies the closed ball property, with the result of Amenta and Bern that dense $\varepsilon$-samples have this property. Edelsbrunner and Shah's Theorem 4.3 also assumes that $P$ is non-degenerate and that every face of the Voronoi diagram meets $S$ generically; the third prerequisite above replaces the first assumption by the general position of $P$ and asks for the second. The survey credits Amenta and Bern with $\varepsilon \le 0.06$ (p. 923); their own proof of Theorem 2 establishes the property for $\varepsilon \le 0.1$ (pp. 492–494), which covers $\varepsilon \le 0.06$.

## Sources

- T. K. Dey, "Curve and surface reconstruction", Chapter 35 of *Handbook of Discrete and Computational Geometry*, 3rd edition, J. E. Goodman, J. O'Rourke and C. D. Tóth (editors), CRC Press, 2017; read in the preliminary version dated July 19, 2017, <http://www.csun.edu/~ctoth/Handbook/chap35.pdf>: the paragraph on the closed ball property before Theorem 35.2.1 (p. 923).
- N. Amenta and M. Bern, "Surface reconstruction by Voronoi filtering", *Discrete & Computational Geometry* 22 (1999), 481–504, <https://doi.org/10.1007/PL00009475>: the definition of good triangles and Theorem 2, p. 486, and its proof, with the closed-ball property, pp. 492–494; authors' version dated August 25, 1998, <http://www.cs.ucdavis.edu/~amenta/pubs/crustTheory.pdf>, proof of Theorem 2, pp. 11–12.
- N. Amenta, S. Choi, T. K. Dey and N. Leekha, "A simple algorithm for homeomorphic surface reconstruction", *Proceedings of the 16th Annual Symposium on Computational Geometry*, ACM, 2000, 213–222, <https://doi.org/10.1145/336154.336207>: Section 2.2 (general position of the sample, a surface through no vertex of the Voronoi diagram, and the closed ball property), p. 215.
- H. Edelsbrunner and N. R. Shah, "Triangulating topological spaces", *International Journal of Computational Geometry & Applications* 7 (1997), 365–378, <https://doi.org/10.1142/S0218195997000223>; read in the conference version, *Proceedings of the 10th Annual Symposium on Computational Geometry*, ACM, 1994, 285–292, <https://doi.org/10.1145/177424.178010>: nondegenerate position of the points, Section 2; generic intersection of a convex polyhedron and a manifold, Section 3; the closed ball property and the generic intersection property, p. 288, and Theorem 4.3, p. 289.
