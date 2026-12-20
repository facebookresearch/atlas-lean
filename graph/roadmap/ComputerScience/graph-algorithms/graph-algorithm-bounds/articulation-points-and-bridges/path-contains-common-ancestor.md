# Paths in a graph pass through a common ancestor in its palm tree

Let $G$ be an undirected graph and let $P$ be a [palm tree](palm-tree.md) formed by directing the
edges of $G$: $P$ has the vertices of $G$ and, for each edge $(v, w)$ of $G$, one arc, from $v$ to
$w$ or from $w$ to $v$, and no other arc. Let $T$ be the spanning tree of $P$. If $p$ is any path
from $v$ to $w$ in $G$, then $p$ contains a vertex that is an
[ancestor](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md) of
both $v$ and $w$ in $T$.

## Depends on

- [Palm tree](palm-tree.md)
- [Ancestor in a depth-first spanning forest](../../traversal-and-connectivity/strongly-connected-components/tree-ancestor.md),
  for ancestors

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §3, Lemma 4 and its proof, p. 151.
