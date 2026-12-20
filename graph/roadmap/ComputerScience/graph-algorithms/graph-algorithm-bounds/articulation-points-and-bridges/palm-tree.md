# Palm tree

A palm tree is a directed graph $P$ whose edges form two disjoint sets, the tree arcs, written
$v \to w$, and the fronds, written $v \dashrightarrow w$, such that:

1. the tree arcs form a spanning tree $T$ of $P$: $T$ contains every vertex of $P$, the undirected
   version of $T$ is connected, one vertex of $T$, its root, is the head of no tree arc, and every
   other vertex is the head of exactly one tree arc;
2. every frond leads from a vertex to one of its [ancestors](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md)
   in $T$: if $v \dashrightarrow w$, then $w \overset{*}{\to} v$, that is, $v$ is reached from $w$
   by zero or more tree arcs.

The undirected version of a directed graph is the graph obtained by making each of its edges
undirected and removing duplicate edges.

## Depends on

- [Ancestor in a depth-first spanning forest](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md),
  for the relation $w \overset{*}{\to} v$

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §1 (undirected version, directed rooted trees, spanning trees, ancestors),
  p. 146; §2, Definition 2, pp. 147–148.
