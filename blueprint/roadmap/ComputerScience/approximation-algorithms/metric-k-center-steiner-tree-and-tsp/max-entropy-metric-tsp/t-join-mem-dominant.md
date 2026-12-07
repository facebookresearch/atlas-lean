# Every `T`-join lies in the `T`-join dominant

In a finite loopless undirected graph,
possibly with parallel edges, let `T` have even cardinality and let `J` be a multiset of edges
whose odd-degree vertices are exactly `T`. Every `T`-odd cut contains an odd number of edges
of `J`, counting multiplicity, and the edge-multiplicity vector of `J` belongs to the dominant.
For a spanning tree, `IsParityCorrection` specializes `T` to its odd-degree vertices; their
cardinality is even by `even_card_oddDegreeVertices`. Finiteness ensures that degrees and cut
sums count all edge occurrences.

Jack Edmonds and Ellis L. Johnson, "Matching, Euler Tours and the Chinese Postman",
Mathematical Programming (1973).
