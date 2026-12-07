# UPS coordinate of an indel call

Let `R` be a word over `α`, read as a reference
sequence, and `x = (t, p, d)` an indel call. Let `a` and `b` be the infimum and the supremum in
`ℕ` of the region of equivalence of `x` (`regionOfEquivalence`), where `sInf ∅ = 0` and the
supremum of an empty or unbounded set is `0`. The UPS (Universal Positioning System) coordinate
of `x` is the quadruple `(t, d₁, a, b)`, where `d₁ = ((x.alt R).drop a).take |d|`, the first
`|d|` letters after the first `a` letters of the alternate sequence of `x` (`IndelCall.alt`), when
`t` is insertion, and `d₁ = (R.drop a).take |d|`, the first `|d|` letters after the first `a`
letters of `R`, when `t` is deletion (fewer letters when the word ends earlier).

## Sources

- M. S. Hasan, X. Wu, L. T. Watson and L. Zhang, "UPS-indel: a Universal Positioning System for Indels", Scientific Reports 7 (2017), 14106, Materials and Methods: the UPS-coordinate, the sign of the type followed by the indel string and by the range of the region of equivalence that the UPS-indel algorithm (Table 2) finds, as the reading of the UPS-coordinate in the UVCF file takes it, where `+ CTTC [62298 − 62302]` means an insertion of `CTTC` at the first position of the range.
