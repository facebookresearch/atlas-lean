# No circular unitig in the doubled de Bruijn graph

The doubled de Bruijn graph
`G_dbl(K)` has no circular unitig: no closed walk `x₀ → x₁ → ⋯ → x_m = x₀` with `m ≥ 1` through
`m` distinct vertices each of whose steps leaves a vertex of out-degree `1` and enters a vertex of
in-degree `1`. Such a walk is a non-branching path `[x₀, …, x_{m-1}]` of `G_dbl(K)`
(`CompactedDeBruijn.IsNonBranching`) that is circular (`CompactedDeBruijn.IsCircular`: the step
`x_{m-1} → x₀` also leaves a vertex of out-degree `1` and enters one of in-degree `1`).

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in directed graphs; Theorem 2).
