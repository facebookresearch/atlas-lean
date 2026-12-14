# Covered occurrence

For lists `s₁`, `s₂`, `s` and `w` and a position `k` (positions are
counted from `0`), the occurrence of `w` at position `k` of `s` is covered when another common
subword `v ≠ w` of `s₁` and `s₂` occurs in `s` at a position `j ≤ k` with `k + |w| ≤ j + |v|`:
`v` is a prefix of `s.drop j` (an element of `(s.drop j).inits`), and the positions
`k, …, k + |w| - 1` lie among the positions `j, …, j + |v| - 1` of that occurrence. The definition
does not ask `w` to occur at position `k`.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1 (occurrences covered by other common subwords).
