# Assadi–Khanna–Li–Yaroslavtsev: space for approximate matching in dynamic graph streams

Assadi, Khanna, Li and Yaroslavtsev showed that computing an $n^{\varepsilon}$-approximate maximum matching in a single-pass dynamic graph stream requires $n^{2 - 3\varepsilon - o(1)}$ space and that $\tilde O(n^{2 - 3\varepsilon})$ space suffices, for every fixed $\varepsilon \in (0, 1/2)$. The two bounds agree in the exponent of $n$, but not up to polylogarithmic factors.

**Theorem (Assadi–Khanna–Li–Yaroslavtsev, 2016).** Consider single-pass streaming algorithms over dynamic graph streams (sequences of edge insertions and deletions) of an $n$-vertex graph that output a matching whose size is within a factor $\alpha$ of the maximum matching of the final graph, with probability at least $2/3$. For every $\varepsilon \in (0, 1/2)$ and $\alpha = n^{\varepsilon}$: (a) there is such an algorithm using $\tilde O(n^{2 - 3\varepsilon})$ space; and (b) every such algorithm uses $n^{2 - 3\varepsilon - o(1)}$ bits of space. The lower bound holds for linear sketches and, more generally, for protocols in the number-in-hand simultaneous communication model: the edges of the graph are partitioned adversarially among several players with shared randomness, and each player sends one message about its own edges to a referee, who outputs the matching.

## Expansion

The upper bound partitions the vertices into groups and uses $\ell_0$-sampling sketches to recover, for many pairs of groups, an edge between them if one exists, combining these edges into a matching of the required size by a sparsification argument. The lower bound constructs hard instances from Ruzsa–Szemerédi graphs, whose edge sets decompose into many large induced matchings: a hidden matching planted among many induced matchings must be found, and an information-complexity argument in the simultaneous model shows that some player must send a long message, which transfers to dynamic streaming algorithms through linear sketching.

Key unstated prerequisites needed before this node is ready for formalization:

- Dynamic graph streams, linear sketches and $\ell_0$-sampling.
- Ruzsa–Szemerédi graphs with many large induced matchings.
- Simultaneous communication complexity and its relation to linear sketching.

## Depends on

- [Semi-streaming graph model with insertion-only, dynamic and random-order edge streams](../semi-streaming-matching-and-vertex-cover/semi-streaming-graph-model.md)
- [Approximate maximum matching and vertex cover in a graph stream](../semi-streaming-matching-and-vertex-cover/approximate-matching-in-graph-streams.md)

## Proof depends on

- [Semi-streaming graph model with insertion-only, dynamic and random-order edge streams](../semi-streaming-matching-and-vertex-cover/semi-streaming-graph-model.md)
- [Approximate maximum matching and vertex cover in a graph stream](../semi-streaming-matching-and-vertex-cover/approximate-matching-in-graph-streams.md)
- [Ruzsa-Szemerédi graphs: edge sets partitioned into large induced matchings](../semi-streaming-matching-and-vertex-cover/ruzsa-szemeredi-graphs.md)

## Sources

- S. Assadi, S. Khanna, Y. Li and G. Yaroslavtsev, “Maximum Matchings in Dynamic Graph Streams and the Simultaneous Communication Model”, *Proceedings of the Twenty-Seventh Annual ACM-SIAM Symposium on Discrete Algorithms* (2016), 1345–1364, [doi:10.1137/1.9781611974331.ch93](https://doi.org/10.1137/1.9781611974331.ch93) (main theorems).
