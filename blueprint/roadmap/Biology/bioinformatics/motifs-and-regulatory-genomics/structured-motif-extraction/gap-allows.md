# Gap Allows

A component starting at `p` with length `n` may precede one starting at `t` when
`p + n + g.fst ≤ t ∧ t ≤ p + n + g.snd`: the components do not overlap and the number
`t - (p + n)` of intervening positions lies in `g`.
