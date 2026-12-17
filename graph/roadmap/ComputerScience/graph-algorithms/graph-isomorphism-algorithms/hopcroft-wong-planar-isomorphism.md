# Hopcroft–Wong linear-time planar graph isomorphism

Hopcroft and Wong decide whether two planar graphs are isomorphic in time linear in the number of vertices, by decomposing into triconnected components, using that a triconnected planar graph has an essentially unique embedding, and reducing embedded graphs by local rewriting.

**Theorem (Hopcroft and Wong, 1974).** There is a deterministic algorithm that, given two finite simple undirected planar graphs $G_1$ and $G_2$ with $n$ vertices each, each given by adjacency lists (a list of neighbours for every vertex), decides whether $G_1$ and $G_2$ are isomorphic in time

$$
O(n)
$$

on a random-access machine. Since a simple planar graph with $n \ge 3$ vertices has at most $3n - 6$ edges, the adjacency lists have total length $O(n)$, so this is linear in the size of the input; graphs with $n \le 2$ are compared directly in constant time. (For adjacency-matrix input, reading the matrix already needs $\Omega(n^2)$ time.)

## Expansion

The algorithm first decomposes each graph into connected, biconnected and triconnected components (Hopcroft–Tarjan), which reduces isomorphism of planar graphs to isomorphism of labeled triconnected planar graphs combined along the decomposition trees, compared by a tree isomorphism algorithm with labels. A triconnected planar graph has a unique combinatorial embedding up to reflection (Whitney), so it suffices to test isomorphism of embedded graphs, that is, of the associated planar maps, allowing reflection. For these the algorithm repeatedly applies a fixed set of reductions (removing degree-two vertices, merging parallel edges, contracting certain edges and faces) that shrink the map by a constant fraction while recording labels, until no rule applies, and the irreducible labeled maps, which have a rigid regular structure, are compared directly; the labels make the reduction invertible up to isomorphism.

A formalization needs the edge bound for planar graphs, Whitney's uniqueness of embeddings of triconnected planar graphs, the decomposition into triconnected components, and invariance of the labeled reductions.

Key unstated prerequisites needed before this node is ready for formalization:

- Edge bound $m \le 3n - 6$ for simple planar graphs with $n \ge 3$ vertices, so that input size is $O(n)$.
- Whitney's theorem: a $3$-connected planar graph has a unique embedding in the sphere up to homeomorphism (and reflection).
- Linear-time decomposition of a graph into biconnected and triconnected components and the corresponding decomposition trees.
- Correctness of the labeled reduction rules: two labeled planar maps are isomorphic if and only if their reductions are.
- Linear-time isomorphism of labeled trees (Aho–Hopcroft–Ullman) for combining components.

## Depends on

None.

## Proof depends on

- [Edge and face bounds for planar graphs](../../../GraphTheory/planar-graphs-and-minors/edge-and-face-bounds-for-planar-graphs.md)

## Sources

- J. E. Hopcroft and J. K. Wong, "Linear time algorithm for isomorphism of planar graphs (preliminary report)", Proceedings of the 6th Annual ACM Symposium on Theory of Computing (STOC 1974), 172–184, [https://doi.org/10.1145/800119.803896](https://doi.org/10.1145/800119.803896) (main theorem, isomorphism of planar graphs in linear time, stated in the introduction; the decomposition and reduction steps in the body).
