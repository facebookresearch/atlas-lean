# Minimum size of a universal set

For an alphabet `α`, a window size `w` and a word length
`k`, `minUniversalSize α w k`, written `β_w(D_{k,σ})` in the source, is the least cardinality of a
universal set of words of length `k` over `α`: the `sInf` of the set of these cardinalities. When
no set is universal, Lean's convention `sInf ∅ = 0` gives `0`.

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", *Bioinformatics* 34(13) (2018) i13–i22, Section 3.1 (the minimum size `β_w(G)` of a universal set, before Proposition 1). https://doi.org/10.1093/bioinformatics/bty258
