# Oriented overlap of two vertex sides

For vertex sides `p = (u₀, s₀)` and
`q = (u₁, s₁)`, the words `u₀` and `u₁` have an `(s₀, s₁)`-oriented overlap,
`suf(orient(u₀, 1 - s₀)) = pre(orient(u₁, s₁))`. Here `orient(x, 0) = x` and
`orient(x, 1) = rc c x` (`BidirectedDeBruijn.decode`), `1 - s` is the other side
(`BidirectedDeBruijn.toggle`), and `suf` and `pre` drop the first and the last letter
(`DeBruijn.kmerEdge`), giving the suffix and the prefix of length `k - 1` of a `k`-mer.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Preliminaries: Strings).
