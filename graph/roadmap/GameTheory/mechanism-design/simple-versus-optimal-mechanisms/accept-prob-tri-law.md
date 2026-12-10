# Accept Prob tri Law

The sale probability of `triLaw θ`, with top value `v = θ.v` and scale `r = θ.r`, at a price
`p` (a value equal to the price buys): `0` if `v < p`, and otherwise `r / (max p 0 + r)`, that
is `1` for `p ≤ 0`, `r / (p + r)` for `0 ≤ p ≤ v`, and the atom mass `r / (v + r)` at `p = v`.
