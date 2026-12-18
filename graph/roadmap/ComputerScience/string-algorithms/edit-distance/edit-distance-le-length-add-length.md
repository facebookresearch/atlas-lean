# The edit distance is at most the total length

For lists `x` and `y` over a type whose
Boolean equality test agrees with equality,
`(editDistance x y).ret.distance ≤ x.length + y.length`: delete every element of `x`, then
insert every element of `y`.

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Appendix A (proof of Lemma 4.3: going from one word to another by deletions followed by insertions).
