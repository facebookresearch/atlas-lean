# LOWPT of a vertex in a depth-first search

Let $G$ be a connected undirected graph with finitely many vertices, whose edges join distinct
vertices, let $P$ be the directed graph that a
[depth-first search](depth-first-search-of-undirected-graph.md) of $G$ generates, with tree arcs $v \to w$
and fronds $v \dashrightarrow w$, and refer to each vertex by its number $\mathrm{NUMBER}(v)$, the
order in which the search reaches it. For a vertex $v$,

$$\mathrm{LOWPT}(v) = \min \bigl( \{ v \} \cup \{ w : v \overset{*}{\to} \dashrightarrow w \} \bigr),$$

where $v \overset{*}{\to} \dashrightarrow w$ means that some
[descendant](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md) $x$
of $v$ in the tree of tree arcs, possibly $x = v$, has a frond $x \dashrightarrow w$. In words,
$\mathrm{LOWPT}(v)$ is the least vertex that can be reached from $v$ along zero or more tree arcs
and then at most one frond.

## Depends on

- [Depth-first search of a connected undirected graph](depth-first-search-of-undirected-graph.md)
- [Ancestor in a depth-first spanning forest](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md),
  for descendants

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §1 (the product of relations), p. 146; §3, definition of LOWPT, p. 150.
