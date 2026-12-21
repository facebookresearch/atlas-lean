# A root that is an articulation point has at least two tree arcs

Let $G$ be an undirected graph and let $P$ be a [palm tree](palm-tree.md) formed by directing the
edges of $G$: $P$ has the vertices of $G$ and, for each edge $(v, w)$ of $G$, one arc, from $v$ to
$w$ or from $w$ to $v$, and no other arc. If the root of the spanning tree of $P$ is an
[articulation point](articulation-point.md) of $G$, then at least two tree arcs of $P$ leave the
root.

## Depends on

- [Palm tree](palm-tree.md)
- [Articulation point](articulation-point.md)

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §3, proof of Lemma 5, p. 151 ("If a is the root of P, then at least two tree
  arcs must emanate from a").
