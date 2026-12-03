# Is Sparse

`s`-sparse facts for weights `w i` on worlds `D i`, defined for any `w` and
`D`: every world with `0 < w i` has `|F| ≤ e^{-s} |H|`, for
`F = facts f bot (D i)` and `H = hallucinations f bot (D i)`. When `w` and every
`D i` are probability vectors, this is Assumption 1 for the prior that draws the
world `D i` with probability `w i`: with probability one, `|F| ≤ e^{-s} |H|`.
