# Demaine–Hajiaghayi–Kawarabayashi contraction decomposition in H-minor-free graphs

Demaine, Hajiaghayi and Kawarabayashi proved that for every fixed graph $H$ and integer $k$, the edges of any $H$-minor-free graph split into $k$ classes such that contracting any one class leaves treewidth $O(k)$, generalizing Baker-style decompositions from planar graphs to all proper minor-closed classes.

**Theorem (Demaine, Hajiaghayi and Kawarabayashi, 2011).** For every finite graph $H$ there is a constant $c_H$ such that for every integer $k \ge 1$ and every finite graph $G$ that does not contain $H$ as a minor, the edge set $E(G)$ can be partitioned into $k$ (possibly empty) classes $E_1, \dots, E_k$ such that, for every $i$, the graph $G / E_i$ obtained by contracting all edges of $E_i$ has treewidth at most $c_H\, k$. For fixed $H$ and $k$, such a partition can be computed in time polynomial in $|V(G)|$.

## Expansion

For planar and bounded-genus graphs the result follows from breadth-first layering of the radial graph: contracting every $k$-th layer of edges leaves a graph of bounded diameter, hence bounded treewidth. For general $H$-minor-free graphs, the proof uses the Robertson–Seymour structure theorem, which writes $G$ as a clique-sum of pieces that are almost embeddable in a surface of bounded genus, with a bounded number of apex vertices and vortices of bounded width. The decomposition is built for each almost-embeddable piece by layering after removing apices and handling vortices, and the clique-sums are glued so that contraction classes interact correctly with the separators; apex vertices are dealt with by a separate argument that keeps their contribution bounded.

A formalization depends on the structure theorem and its algorithmic version, layering in bounded-genus graphs, and the behavior of treewidth under contraction and clique-sums.

Key unstated prerequisites needed before this node is ready for formalization:

- Minors and the minor relation; treewidth and its monotonicity under taking minors (in particular contractions).
- The Robertson–Seymour structure theorem for $H$-minor-free graphs (clique-sums of almost-embeddable graphs) and a polynomial-time algorithm computing such a decomposition for fixed $H$.
- Treewidth of bounded-genus graphs of bounded radius, and treewidth of clique-sums.
- The layering argument producing $k$ contraction classes in a graph of bounded genus.

## Depends on

- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Proof depends on

- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Tree-width does not increase under taking minors](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most-2.md)
- [Graph minor theorem (Robertson–Seymour)](../../../GraphTheory/planar-graphs-and-minors/graph-minors/graph-minor-theorem.md)

## Sources

- E. D. Demaine, M. Hajiaghayi and K. Kawarabayashi, "Contraction decomposition in $H$-minor-free graphs and algorithmic applications", Proceedings of the 43rd Annual ACM Symposium on Theory of Computing (STOC 2011), 441–450, [https://doi.org/10.1145/1993636.1993696](https://doi.org/10.1145/1993636.1993696) (main decomposition theorem, as stated in the abstract).
