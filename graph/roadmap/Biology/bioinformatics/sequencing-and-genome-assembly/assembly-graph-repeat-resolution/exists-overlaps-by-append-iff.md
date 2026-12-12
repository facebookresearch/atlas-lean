# Overlaps of padded labels

Let `|T| = |T'| = L`, `|A₀| = L`, `|B| = L + 1`, and let `c` not occur in `T'`. Then
`A₀ ++ [c] ++ T` overlaps `T' ++ B` (by some length) exactly when `T` overlaps `T'` or the
two strings are equal; and it overlaps `T' ++ B` by a length less than `2 L + 1` exactly when `T`
overlaps `T'`.

## Sources

- R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap digraphs*, arXiv:1504.04616 (2015), Appendix A.3, proof of Lemma 3.5.
