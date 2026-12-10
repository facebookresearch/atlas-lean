# Unitig of the bidirected de Bruijn graph

A walk `[(u₀, s₀), …, (u_n, s_n)]` of
`G_bid(K)` through pairwise distinct vertex sides with `d(u_i, 1 - s_i) = 1` for `0 ≤ i < n` and
`d(u_i, s_i) = 1` for `0 < i ≤ n`. The source requires instead that the walk is not a periodic
cycle; `nodup_of_isBidWalk` gives hypotheses under which the two notions agree.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in bidirected graphs).
