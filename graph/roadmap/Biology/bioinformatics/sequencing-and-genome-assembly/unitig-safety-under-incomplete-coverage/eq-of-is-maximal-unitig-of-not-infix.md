# At most one unsafe maximal unitig under perfect coverage (derived)

Let `1 ≤ k` and let `X`
be a string such that `G_basic(sp_k(X))`, where `sp_k(X)` is `DeBruijnJunctions.vertices {X} k`, has
no circular unitig: no non-branching path `p` (`CompactedDeBruijn.IsNonBranching`) is circular
(`CompactedDeBruijn.IsCircular`: its last and first vertices form an edge from a vertex of
out-degree `1` to a vertex of in-degree `1`). If `w` and `w'` are maximal unitigs of
`G_basic(sp_k(X))` (`IsMaximalUnitig`) and neither `spell w` nor `spell w'` is a substring of `X`,
then `w = w'`.

## Sources

- derived from A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Corollary 1 ("this can hold for at most one unitig"), here for maximal unitigs of a graph with no circular unitig.
