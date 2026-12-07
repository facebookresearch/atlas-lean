# Face-to-face tetrahedralizations and their dual graphs

Let $S$ be a finite set of points in $\mathbb{R}^3$ whose convex hull is three-dimensional. A face-to-face tetrahedralization of $S$ is a finite collection of nondegenerate tetrahedra with union $\operatorname{conv}(S)$ and combined vertex set exactly $S$. Two distinct tetrahedra have empty intersection or meet in a face of both: a common vertex, edge, or triangular facet. No general-position assumption is imposed on $S$; subsets of its sites may be coplanar.

For a Hamiltonian traversal, the dual graph has one vertex per tetrahedron. Two distinct vertices are adjacent exactly when the corresponding tetrahedra share a full triangular facet; sharing only a vertex or an edge does not count. A tetrahedralization is Hamiltonian if this graph has a Hamiltonian path, so the tetrahedra can be visited exactly once each by crossing a triangular facet at every step.

## Depends on

- [Graph with a Hamiltonian path](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-path.md)

## Sources

- S.-W. Cheng, T. K. Dey and J. R. Shewchuk, *Delaunay Mesh Generation*, CRC Press, 2012: [§1.5](https://people.eecs.berkeley.edu/~jrs/papers/meshbook/chapter1.pdf#page=17), Definitions 1.3–1.4, for simplices and common faces; [§2.1](https://people.eecs.berkeley.edu/~jrs/papers/meshbook/chapter2.pdf), Definition 2.1 and its extension to higher dimensions on p. 32, for the all-sites convex-hull triangulation.
- [The Open Problems Project, problem 29](https://topp.openproblem.net/p29), for the Hamiltonian-path question. Escalona, Fabila-Monroy and Urrutia, [arXiv:1210.5484v1, §1](https://arxiv.org/abs/1210.5484v1), for the face-adjacency convention.
