# Cpp Tail

The rational expression `(r - p) / (y (1 - p) m ^ n - (y (1 - p) - (r - p)))`, `m = r / p`,
with Lean's division (`x / 0 = 0`). For `0 < p < 1`, `0 ≤ r ≤ 1`, `p ≠ r` and `0 ≤ y ≤ 1` its
denominator is nonzero, and it is nonnegative, nonincreasing in `n`, at most `1` and `1` at
`n = 0`: facts that this definition does not state, which the proofs of this file use. When
moreover `0 < r` and `0 < y`, it is the tail `P(H_y > n)` of the i.i.d. branch lengths whose
coalescent point process, stopped at depth `T`, has the law of the genealogy of the kept tips of a
`(p, r)`-linear-fractional Galton–Watson tree whose tips are kept independently with probability
`y`, given that a tip is kept (`toReal_genealogy_linearFractional_div`,
`toReal_genealogy_linearFractional_div_eq_measure`); for `y = 1` (every tip kept) it is
`(r - p) / ((1 - p) m ^ n - (1 - r))` (`cppTail_one`). It need not be a tail for other
parameters: for `p = r` (the critical case) it is `0` for every `n`.
