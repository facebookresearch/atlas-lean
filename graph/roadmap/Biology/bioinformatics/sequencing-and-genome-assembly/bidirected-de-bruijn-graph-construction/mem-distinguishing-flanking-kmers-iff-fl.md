# Distinguishing flanking k-mers flank maximal shared substrings

A word `x` is a
distinguishing flanking `k`-mer of the targets `T` and the D-list `D` exactly when `x` is not a
`k`-mer of a sequence of `T` and, for some sequence `s` of `D` and positions `i + k ≤ j ≤ |s|`
such that the substring `s.extract i j` (the letters of `s` at the positions `i ≤ p < j`) is
contained in some sequence of `T` but, extended by one letter of `s` to the left or to the right,
is contained in no sequence of `T` (`IsMaximalShared`), `x` is the `k`-mer of `s` immediately
upstream of that substring (starting at position `i - 1`, for `0 < i`) or the one immediately
downstream of it (ending at position `j`, for `j < |s|`).

## Sources

- D. K. Sullivan et al., *Accurate quantification of nascent and mature RNAs from single-cell and single-nucleus RNA-seq*, Nucleic Acids Research 53(1) (2025), gkae1137, Materials and methods, "The D-list".
