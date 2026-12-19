# Recurrence for LOWPT

Let $G$ be a connected undirected graph with finitely many vertices, whose edges join distinct
vertices, let $P$ be the directed graph that a
[depth-first search](depth-first-search-of-undirected-graph.md) of $G$ generates, with tree arcs $v \to w$
and fronds $v \dashrightarrow w$, and let [LOWPT](lowpt.md) be defined from this
search. Then for every vertex $v$,

$$\mathrm{LOWPT}(v) = \min \bigl( \{ \mathrm{NUMBER}(v) \} \cup \{ \mathrm{LOWPT}(w) : v \to w \} \cup \{ \mathrm{NUMBER}(w) : v \dashrightarrow w \} \bigr).$$

## Remarks

The source's claims beyond the statement above. The source notes that, by this recurrence, one
depth-first search of a palm tree $P$ suffices to compute LOWPT at every vertex of $P$ (p. 151).

## Depends on

- [Depth-first search of a connected undirected graph](depth-first-search-of-undirected-graph.md)
- [LOWPT of a vertex in a depth-first search](lowpt.md)

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §3, the displayed formula for LOWPT after Corollary 6, p. 151.
