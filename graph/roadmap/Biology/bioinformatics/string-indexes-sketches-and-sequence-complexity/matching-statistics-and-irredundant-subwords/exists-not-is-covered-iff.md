# Positions of uncovered occurrences in the first string

Position `k` of `s₁` holds an
occurrence of some common subword of `s₁` and `s₂` that is not covered if and only if
`0 < l_{s₁}(k)` and either `k = 0` or `l_{s₁}(k - 1) ≤ l_{s₁}(k)`.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Discovery of the irredundant common subwords (occurrences `i` whose length is greater than or equal to the length stored at `i - 1`).
