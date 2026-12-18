# In depth-first search, proper ancestors are numbered first

Let $G$ be a connected undirected graph with finitely many vertices, whose edges join distinct
vertices, run a [depth-first search](depth-first-search-of-undirected-graph.md) of $G$, and let
$T$ be the set of its tree arcs. If $u$ is a proper
[ancestor](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md) of $v$
in $T$, that is, $u \ne v$ and $v$ is reached from $u$ by one or more tree arcs, then
$\mathrm{NUMBER}(u) < \mathrm{NUMBER}(v)$.

## Depends on

- [Result of the depth-first search from a start vertex](depth-first-search-of-undirected-graph.md)
- [Adjacency structure of a simple graph](adjacency-structure-of-a-simple-graph.md), for the
  adjacency structure of $G$ that the search runs through
- [Ancestor in a depth-first spanning forest](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md),
  for ancestors

## Proof depends on

- [The procedure DFS and left-first depth-first search](dfs-procedure-and-left-first-search.md),
  for the search having a result, numbering the vertices in the order in which the left-first
  search discovers them and building its tree arcs as that search records parents
- [In preorder, a DFS parent precedes its child](../../traversal-and-connectivity/depth-first-search/parent-before-child.md),
  for "The arcs v → w run from smaller numbered points to larger numbered points" (p. 149)

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §2, proof of Theorem 1, p. 149; §3, the numbering before Lemma 4, p. 150.
