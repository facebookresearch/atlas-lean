# Walk map from the doubled to the bidirected graph

The map `F_W` sending a list
`[x₀, …, x_n]` of words to `[signed c x₀, …, signed c x_n]`, each word replaced by its canonical
strand with a strand bit (`BidirectedDeBruijn.signed`). Under the hypotheses of `bijOn_signed`,
`signed c` is the source's bijection `F_V` from the vertices of `G_dbl(K)` onto the vertex sides
of `G_bid(K)`, sending `x` to the vertex side `(u, s)` with `orient(u, s) = x`.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (The relationship between the doubled dBG and the bidirected dBG).
