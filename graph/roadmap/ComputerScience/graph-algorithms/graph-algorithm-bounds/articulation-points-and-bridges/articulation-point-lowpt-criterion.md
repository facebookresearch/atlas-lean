# Articulation points from LOWPT values

Let $G$ be a connected undirected graph with finitely many vertices, whose edges join distinct
vertices, let $P$ be the directed graph that a
[depth-first search](depth-first-search-of-undirected-graph.md) of $G$ generates, with tree arcs $v \to w$,
let $T$ be the tree they form, refer to each vertex by its number, and let
[LOWPT](lowpt.md) be defined from this search.

1. Let $a$, $v$ and $w$ be three distinct vertices, where $a \to v$ is a tree arc and $w$ lies
   outside the set of
   [descendants](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md)
   of $v$ in $T$. Then $\mathrm{LOWPT}(v) \ge a$ implies that $a$ is an
   [articulation point](articulation-point.md) of $G$ and that removing $a$ disconnects $v$ from $w$:
   every path from $v$ to $w$ in $G$ passes through $a$.
2. Conversely, for every articulation point $a$ of $G$ there are vertices $v$ and $w$ such
   that $a$, $v$ and $w$ are distinct, $a \to v$ is a tree arc, $w$ is not a descendant of $v$ in
   $T$, and $\mathrm{LOWPT}(v) \ge a$.

## Depends on

- [Depth-first search of a connected undirected graph](depth-first-search-of-undirected-graph.md)
- [LOWPT of a vertex in a depth-first search](lowpt.md)
- [Articulation point](articulation-point.md)
- [Ancestor in a depth-first spanning forest](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md),
  for descendants

## Proof depends on

- [Depth-first search of a connected graph generates a palm tree](dfs-generates-a-palm-tree.md),
  for the fronds leading to ancestors
- [Depth-first search directs each edge in one and only one direction](dfs-directs-each-edge-once.md),
  for $P$ being obtained by orienting the edges of $G$, as Lemma 4 and the root step require
- [In depth-first search, proper ancestors are numbered first](ancestors-are-numbered-first.md),
  for the proper ancestors of $a$ being numbered below $a$
- [Paths in a graph pass through a common ancestor in its palm tree](path-contains-common-ancestor.md), for
  the converse, by Lemma 4 of the source
- [A root that is an articulation point has at least two tree arcs](root-articulation-point-has-two-tree-arcs.md),
  for the converse when $a$ is the root

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §3, the numbering and LOWPT, p. 150; Lemma 5 and its proof, p. 151.
