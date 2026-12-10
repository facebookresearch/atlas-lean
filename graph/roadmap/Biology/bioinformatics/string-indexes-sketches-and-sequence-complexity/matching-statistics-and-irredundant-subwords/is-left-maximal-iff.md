# Left-maximal occurrences in the first string

For every list `w` and position `k`, the
occurrence of `w` at position `k` of `s₁` is left-maximal (`IsLeftMaximal`, which does not ask `w`
to occur there) if and only if `k = 0` or `l_{s₁}(k - 1) ≤ |w|`.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Discovery of the irredundant common subwords (occurrences that cannot be covered by a subword appearing at position `i - 1`).
