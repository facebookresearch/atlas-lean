# An uncovered occurrence in the first string cannot be omitted

Let `w` be a common subword
of `s₁` and `s₂` with an occurrence at position `k` of `s₁` that is not covered. Then every finite
set `P` of common subwords of `s₁` and `s₂` with `w ∉ P` has superimposed score at position `k`
less than `l_{s₁}(k)`.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1 (the subword `w` is necessary to compute the matching statistics).
