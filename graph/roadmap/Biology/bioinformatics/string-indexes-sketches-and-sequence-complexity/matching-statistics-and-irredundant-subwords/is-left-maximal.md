# Left-maximal occurrence

For lists `s₁`, `s₂`, `s` and `w` and a position `k`, the
occurrence of `w` at position `k` of `s` is left-maximal when it cannot be covered from the left:
no common subword `v` of `s₁` and `s₂` occurs in `s` at a position `j < k` and ends where `w` ends,
`j + |v| = k + |w|`.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Discovery of the irredundant common subwords (left-maximal occurrences).
