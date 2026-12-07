# Indel call valid on a reference

Let `R` be a word over `α`, read as a reference
sequence. An indel call `(t, p, d)` is valid on `R` when its indel string `d` is nonempty and
either `t` is insertion and `p ≤ |R|`, or `t` is deletion, `p + |d| ≤ |R|` and `d` is the word
`(R.drop p).take |d|` of the `|d|` letters of `R` that follow its first `p` letters, which is
`R[p+1..p+|d|]` when the letters of `R` are numbered from `1`.

## Sources

- M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System for Indels", Scientific Reports 7 (2017), 14106, Materials and Methods, "Alternate Sequence": an indel is an insertion or a deletion that occurs at a given position in the reference sequence.
