# Navigational data structure for `k`-mer sets

A constructor `const`, mapping a set of
`k`-mers to a bit string, and a query `neighb`, mapping a bit string and a `k`-mer to a set of
`k`-mers, such that for every set `S ⊆ Σ^k` and every `x ∈ S`, `neighb (const S) x` is the set
of one-character extensions of `x` that lie in `S` (`extensions x ∩ S`, for `k ≥ 1` the neighbours
of `x` in the node-centric de Bruijn graph of `S`, by `mem_extensions_inter_iff`). Nothing is
required of `neighb (const S) x` for `x ∉ S`.

## Sources

- R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352 (arXiv:1401.5383v4), Section 4.
