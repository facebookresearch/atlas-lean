# Alternate sequence of an indel call

Let `R` be a word over `α`, read as a reference
sequence, and `(t, p, d)` an indel call. Its alternate sequence on `R` is
`R.take p ++ d ++ R.drop p`, obtained by inserting `d` after the first `p` letters of `R`, when
`t` is insertion, and `R.take p ++ R.drop (p + |d|)`, obtained by deleting the `|d|` letters that
follow the first `p` letters of `R`, when `t` is deletion. With the letters of `R` numbered from
`1`, these are `R[1..p] d R[p+1..]` and `R[1..p] R[p+|d|+1..]`. Here `R.take p` keeps and
`R.drop p` removes the first `min p |R|` letters of `R`, so the formula applies to every call.

## Sources

- M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System for Indels", Scientific Reports 7 (2017), 14106, Materials and Methods, "Alternate Sequence": the alternate sequence `R′_I = R + p` of an insertion `p` and `R′_D = R − p` of a deletion `p`.
