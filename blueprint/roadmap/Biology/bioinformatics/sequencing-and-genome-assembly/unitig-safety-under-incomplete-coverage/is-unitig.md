# Unitig

For a finite set `K` of words, a walk `w = (x₀, …, x_m)` of the basic de Bruijn
graph `G_basic(K)` (`CompactedDeBruijn.IsWalk K w`: a nonempty list of elements of `K`, each joined
to the next by an edge `CompactedDeBruijn.deBruijnAdj K`) that is not a periodic cycle
(`IsPeriodicCycle`) and in which `d⁻(xᵢ) = 1` for `1 ≤ i ≤ m` and `d⁺(xᵢ) = 1` for `0 ≤ i ≤ m - 1`,
with the in- and out-degrees `CompactedDeBruijn.inDeg K` and `CompactedDeBruijn.outDeg K` of
`G_basic(K)`. A unitig need not be maximal (`IsMaximalUnitig`).

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in directed graphs).
