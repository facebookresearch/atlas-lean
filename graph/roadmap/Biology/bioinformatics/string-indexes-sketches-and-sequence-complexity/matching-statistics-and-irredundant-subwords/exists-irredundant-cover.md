# Every occurrence of a common subword lies inside an irredundant one

Let `s` be `s₁` or
`s₂`. For every common subword `w` of `s₁` and `s₂` occurring at position `k` of `s`, some
irredundant common subword `v` occurs in `s` at a position `j ≤ k` with `k + |w| ≤ j + |v|`
(possibly `v = w` and `j = k`).

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1 (every occurrence of a common subword is covered by some occurrence of a subword in `I_{s₁, s₂}`).
