# Vertices numbered during a depth-first call are descendants of its vertex

Let $G$ be a connected undirected graph with finitely many vertices, whose edges join distinct
vertices, run a [depth-first search](depth-first-search-of-undirected-graph.md) of $G$, and let
$T$ be the set of its tree arcs. For every vertex $w$, every vertex numbered during the execution
of the call $\mathrm{DFS}(w, \cdot)$, from its start to its return, is a
[descendant](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md) of
$w$ in $T$: it is reached from $w$ by zero or more tree arcs.

## Depends on

- [Result of the depth-first search from a start vertex](depth-first-search-of-undirected-graph.md)
- [Adjacency structure of a simple graph](adjacency-structure-of-a-simple-graph.md), for the
  adjacency structure of $G$ that the search runs through
- [Ancestor in a depth-first spanning forest](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md),
  for descendants

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §2, proof of Theorem 1, p. 150 ("all vertices numbered during execution of
  DFS (w,-) are descendants of w").
