# Semi-streaming bipartiteness testing

Bipartiteness of an insertion-only edge stream can be decided in $O(n \log n)$ bits by tracking a $2$-coloured spanning forest.

## Statement

Let $n \ge 2$ and consider insertion-only streams of undirected edges on $V = \{1, \dots, n\}$. Maintaining a spanning forest $F$ with a $2$-coloring of each tree component, and recording whether any edge not added to $F$ joins two vertices of the same color, decides whether the graph of the stream is bipartite using $O(n \log n)$ bits.

## Depends on

- [Semi-streaming graph model with insertion-only, dynamic and random-order edge streams](../part-01/semi-streaming-graph-model.md)
- [Randomized streaming algorithm with $s$ bits of memory](../../../frequency-moments-of-data-streams/streaming-algorithm.md)

## Proof depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../../frequency-moments-of-data-streams/streaming-algorithm.md)

## Sources

- J. Feigenbaum, S. Kannan, A. McGregor, S. Suri, and J. Zhang, "On graph problems in a semi-streaming model", *Theoretical Computer Science* 348(2–3):207–216, 2005, Section 3, [https://doi.org/10.1016/j.tcs.2005.09.013](https://doi.org/10.1016/j.tcs.2005.09.013).
