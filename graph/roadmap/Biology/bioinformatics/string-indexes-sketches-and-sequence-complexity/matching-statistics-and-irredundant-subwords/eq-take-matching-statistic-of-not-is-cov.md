# The word at an uncovered occurrence in the first string

If a common subword `w` of `s₁`
and `s₂` occurs at position `k` of `s₁` and this occurrence is not covered, then `w` is the
longest match `(s₁.drop k).take (l_{s₁}(k))`.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1.
