# Irredundant common subwords are longest matches

Every irredundant common subword of `s₁`
and `s₂` is `(s₁.drop k).take (l_{s₁}(k))` for some position `k < |s₁|`, or
`(s₂.drop k).take (l_{s₂}(k))` for some position `k < |s₂|`, where `l_{s₂}` denotes the matching
statistics of `s₂` against `s₁`.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, section Irredundant common subwords (the bound `m + n`) and Discovery of the irredundant common subwords.
