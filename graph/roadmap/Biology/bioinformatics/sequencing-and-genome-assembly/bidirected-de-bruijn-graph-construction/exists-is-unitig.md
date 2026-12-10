# A linear set is a single unitig

Let `k ≥ 1` and let `S` be a nonempty linear set of
`k`-mers (`IsLinear k S`). Then the node-centric de Bruijn graph of `S` (the base
`CompactedDeBruijn.deBruijnAdj`) is a single unitig: some unitig `p` of the graph
(`IsUnitig S p`), not circular, has exactly the elements of `S`.

## Sources

- R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352 (arXiv:1401.5383v4), Section 3 (a linear set's graph is a simple path).
