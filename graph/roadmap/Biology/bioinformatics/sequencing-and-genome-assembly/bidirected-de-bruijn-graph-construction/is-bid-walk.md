# Walk of the bidirected de Bruijn graph

A nonempty list
`t = [(u₀, s₀), …, (u_n, s_n)]` of vertex sides of `G_bid(K)` such that
`{(u_{i-1}, 1 - s_{i-1}), (u_i, s_i)}` is an edge for every `1 ≤ i ≤ n`: the walk enters `u_i` at
the side `s_i` and leaves it at the side `1 - s_i`. Its first endpoint side is `(u₀, s₀)` and its
last endpoint side is `(u_n, 1 - s_n)`.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in bidirected graphs).
