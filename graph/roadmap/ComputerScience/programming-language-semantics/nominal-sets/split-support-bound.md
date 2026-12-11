# Split Support Bound

Explicit computable upper bound on the support size of a split in Lemma 3, for a bound `k` on
the sum of the two witnessing subfamilies' dimensions, an orbit-count bound `l`, and a dimension
bound `d`: `splitSupportBound 0 l d = 0` and
`splitSupportBound (k + 1) l d = l * (d + splitSupportBound k (l * (d + 1) ^ d) d)`.
