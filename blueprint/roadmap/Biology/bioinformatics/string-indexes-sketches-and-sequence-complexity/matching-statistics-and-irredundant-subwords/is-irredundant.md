# Irredundant common subword

For lists `s₁` and `s₂` over a type with decidable equality,
a list `w` is an irredundant common subword of `s₁` and `s₂` when it is a common subword and at
least one of its occurrences in `s₁` or in `s₂` is not covered by other common subwords; the
positions of the occurrences of `w` in a list `s` are the elements of `occurrences w s`. A common
subword that is not irredundant is redundant.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1.
