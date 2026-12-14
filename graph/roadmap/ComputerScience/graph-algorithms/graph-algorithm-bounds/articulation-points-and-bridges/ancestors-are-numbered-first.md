# In depth-first search, proper ancestors are numbered first

Let $G$ be a connected undirected graph with finitely many vertices, whose edges join distinct
vertices, run a [depth-first search](depth-first-search-of-undirected-graph.md) of $G$, and let
$T$ be the set of its tree arcs. If $u$ is a proper
[ancestor](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md) of $v$
in $T$, that is, $u \ne v$ and $v$ is reached from $u$ by one or more tree arcs, then
$\mathrm{NUMBER}(u) < \mathrm{NUMBER}(v)$.

## Remarks

The source, which refers to vertices by their numbers, writes "If u is an ancestor of v in the
spanning tree T of P, then u < v" (p. 150), while "Every vertex is an ancestor and a descendant of
itself" (p. 146); the page states the inequality for proper ancestors.

## Depends on

- [Depth-first search of a connected undirected graph](depth-first-search-of-undirected-graph.md)
- [Ancestor in a depth-first spanning forest](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md),
  for ancestors

## Proof depends on

- [In preorder, a DFS parent precedes its child](../../traversal-and-connectivity/depth-first-search/parent-before-child.md),
  for "The arcs v → w run from smaller numbered points to larger numbered points" (p. 149)

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §2, proof of Theorem 1, p. 149; §3, the numbering before Lemma 4, p. 150.
