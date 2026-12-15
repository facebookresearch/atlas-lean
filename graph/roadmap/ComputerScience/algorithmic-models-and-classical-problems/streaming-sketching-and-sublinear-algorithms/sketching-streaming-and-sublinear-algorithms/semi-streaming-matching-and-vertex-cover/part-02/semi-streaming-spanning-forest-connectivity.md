# Semi-streaming connectivity via a spanning forest

Maintaining a spanning forest of an insertion-only edge stream decides connectivity in $O(n \log n)$ bits.

## Statement

Let $n \ge 2$ and consider insertion-only streams of undirected edges on $V = \{1, \dots, n\}$. Maintaining a maximal spanning forest $F$ (inserting each edge $(u, v)$ if $u$ and $v$ lie in different components of $F$) stores at most $n - 1$ edges, i.e. $O(n \log n)$ bits, and $F$ has the same connected components as the graph of the stream; so the algorithm decides $s$-$t$ connectivity and global connectivity exactly.

## Depends on

- [Semi-streaming graph model with insertion-only, dynamic and random-order edge streams](../part-01/semi-streaming-graph-model.md)
- [Randomized streaming algorithm with $s$ bits of memory](../../../frequency-moments-of-data-streams/streaming-algorithm.md)

## Proof depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../../frequency-moments-of-data-streams/streaming-algorithm.md)

## Sources

- J. Feigenbaum, S. Kannan, A. McGregor, S. Suri, and J. Zhang, "On graph problems in a semi-streaming model", *Theoretical Computer Science* 348(2–3):207–216, 2005, Section 3.1, Algorithm 1, [https://doi.org/10.1016/j.tcs.2005.09.013](https://doi.org/10.1016/j.tcs.2005.09.013).
