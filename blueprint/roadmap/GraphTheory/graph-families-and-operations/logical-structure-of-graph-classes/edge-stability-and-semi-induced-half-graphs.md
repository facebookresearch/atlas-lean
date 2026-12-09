# Edge stability is exclusion of a semi-induced half-graph

The half-graph $H_k$ has two disjoint lists of vertices $a_1,\ldots,a_k$ and $b_1,\ldots,b_k$, with edges precisely $a_i b_j$ for $i<j$. A graph contains $H_k$ *semi-induced* if it has $2k$ distinct vertices with exactly these adjacencies **between** the two lists. Edges within either list are unrestricted.

For a class $\mathcal C$ of simple undirected graphs, the adjacency formula $E(x;y)$ is [stable](monadically-stable-and-monadically-dependent-classes.md) in $\mathcal C$ if and only if there is a $k\ge 1$ such that no member of $\mathcal C$ contains $H_k$ semi-induced. This tests the edge formula alone, not all first-order formulas.

## Why semi-induced suffices

A semi-induced $H_k$ gives an order pattern by reading off its cross-edges. Conversely, in an order pattern for $E$ the rows are distinct from one another, as are the columns, but a row vertex may also occur as a column vertex. At most one index has $a_i=b_i$: two such indices would require opposite values for the same undirected edge. Discard that index if present. Whenever a pair $(a_i,b_i)$ is retained, at most two other pairs meet it. Thus from arbitrarily long patterns one can retain arbitrarily many disjoint pairs; in their original order they still have precisely the required cross-edges.

## Examples

- In a complete graph every edge between disjoint vertex sets is present, whereas $a_i b_i$ is missing in $H_k$. In fact the class of complete graphs is stable for all formulas, although it is not nowhere dense.
- In $H_k$ the two displayed lists witness the order pattern of length $k$ for $E(x;y)$. The class of all finite half-graphs therefore fails stability already in the uncolored graph, and is not monadically stable.

## Depends on

- [Stability of a formula in a class](monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

## Sources

- J. Gajarský et al., [“Flipper Games for Monadically Stable Graph Classes”](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.128/LIPIcs.ICALP.2023.128.pdf), ICALP 2023, §2, p. 128:7: semi-induced bipartite subgraphs and the stable-edge characterization, with the strict $i<j$ convention.
- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory,” *European Journal of Combinatorics* 36 (2014), 322–330, [accepted manuscript](https://eprints.whiterose.ac.uk/id/eprint/101104/1/adlersquare-ejc.pdf), §5, discussion following Theorem 9 (complete graphs).
- S. Toruńczyk, “Flip-width: Cops and Robber on dense graphs,” FOCS 2023, [full version](https://arxiv.org/pdf/2302.00352v3), §10.1, discussion following Fact 10.5 (half-graphs).
