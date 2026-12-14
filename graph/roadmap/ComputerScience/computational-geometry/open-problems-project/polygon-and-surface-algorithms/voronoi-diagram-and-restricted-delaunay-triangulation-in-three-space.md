# Voronoi diagram, Delaunay triangulation and restricted Delaunay triangulation in three-space

Let $P \subset \mathbb{R}^3$ be a finite set of points and write $d$ for the Euclidean distance.

**Voronoi diagram.** The *Voronoi cell* of $p \in P$ is

$$V_p = \{x \in \mathbb{R}^3 : d(x, p) \le d(x, q) \text{ for all } q \in P\}.$$

The *Voronoi diagram* $\operatorname{Vor} P$ of $P$ is the collection of the Voronoi cells and their faces, where a *face* of $V_p$ is $V_p$ itself or a nonempty intersection $V_p \cap H$ with a plane $H$ such that $V_p$ lies in one of the two closed half-spaces bounded by $H$. The *vertices*, *edges* and two-dimensional *faces* of $\operatorname{Vor} P$ are its faces of dimension $0$, $1$ and $2$.

**Delaunay triangulation.** A *$k$-simplex* is the convex hull of $k + 1$ affinely independent points. The *Delaunay triangulation* $\operatorname{Del} P$ consists of the simplices $\operatorname{conv}\{p_0, \dots, p_k\}$ with vertices $p_0, \dots, p_k \in P$ such that $V_{p_0} \cap \dots \cap V_{p_k} \ne \emptyset$.

**General position.** Amenta, Choi, Dey and Leekha assume that $P$ is *in general position*, "to keep the description simple", in this form: $\operatorname{Del} P$ has an edge $pq$ exactly when $V_p$ and $V_q$ share a two-dimensional face of $\operatorname{Vor} P$, a triangle $pqr$ exactly when $V_p$, $V_q$ and $V_r$ share an edge, and a tetrahedron $pqrs$ exactly when $V_p$, $V_q$, $V_r$ and $V_s$ share a vertex.

**Restricted Delaunay triangulation.** For a set $S \subseteq \mathbb{R}^3$, the *restricted Delaunay triangulation* $\operatorname{Del} P|_S$ consists of the simplices $\operatorname{conv}\{p_0, \dots, p_k\}$ of $\operatorname{Del} P$ such that $V_{p_0} \cap \dots \cap V_{p_k} \cap S \ne \emptyset$. For a set $K$ of simplices, its *underlying space* $|K|$ is the union of its simplices.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. K. Dey, "Curve and surface reconstruction", Chapter 35 of *Handbook of Discrete and Computational Geometry*, 3rd edition, J. E. Goodman, J. O'Rourke and C. D. Tóth (editors), CRC Press, 2017; read in the preliminary version dated July 19, 2017, <http://www.csun.edu/~ctoth/Handbook/chap35.pdf>: the glossary entries "Simplex", "Simplicial complex" (with the underlying space), "Voronoi diagram" and "Delaunay triangulation" (p. 915), and "Restricted Voronoi" and "Restricted Delaunay" (p. 921).
- N. Amenta, S. Choi, T. K. Dey and N. Leekha, "A simple algorithm for homeomorphic surface reconstruction", *Proceedings of the 16th Annual Symposium on Computational Geometry*, ACM, 2000, 213–222, <https://doi.org/10.1145/336154.336207>: Section 2.2, the general position of the sample and the edges, triangles and tetrahedra of the Delaunay triangulation, p. 215.
