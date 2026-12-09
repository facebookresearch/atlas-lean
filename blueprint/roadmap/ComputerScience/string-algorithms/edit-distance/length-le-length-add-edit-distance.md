# Lengths differ by at most the edit distance

For lists `x` and `y` over a type whose
Boolean equality test agrees with equality,
`y.length ≤ x.length + (editDistance x y).ret.distance`.

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 2 (the remark `ed (X, ∅) = n`) and Appendix A (proof of Lemma 4.1: on words of equal length, deletions and insertions are equally many).
