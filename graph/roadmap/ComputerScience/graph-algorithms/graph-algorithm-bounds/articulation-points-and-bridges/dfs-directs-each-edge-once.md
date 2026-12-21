# Depth-first search directs each edge in one and only one direction

Let $G$ be a connected undirected graph with finitely many vertices, whose edges join distinct
vertices, and let $P$ be the directed graph that a
[depth-first search](depth-first-search-of-undirected-graph.md) of $G$ generates, from any start vertex and
with any adjacency structure. Then every edge $(v, w)$ of $G$ receives exactly one
direction: $P$ has an arc from $v$ to $w$ or an arc from $w$ to $v$, a tree arc or a frond, but
not both.

## Depends on

- [Depth-first search of a connected undirected graph](depth-first-search-of-undirected-graph.md)

## Proof depends on

- [Depth-first search discovers every reachable vertex](../../traversal-and-connectivity/depth-first-search/preorder-complete.md),
  for every vertex being numbered, so that, as the proof observes, no edge is inspected before
  both of its ends have numbers
- [In preorder, a DFS parent precedes its child](../../traversal-and-connectivity/depth-first-search/parent-before-child.md),
  for the tree arcs leading from a lower number to a higher one

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §2, proof of Theorem 1, p. 149.
