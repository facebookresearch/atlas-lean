# Sale probability at any price

`saleProb f a b p = survival f a (max a (min b p))`, the
sale probability `S` at `p` clamped to `[a, b]`. For a continuous positive density `f` on
`[a, b]` with `∫_a^b f = 1` it is `1` for `p ≤ a`, `1 - ∫_a^p f` for `a ≤ p ≤ b` and `0` for
`p ≥ b`, the probability of a value above `p`; the density has no atoms, so this is also the
probability of a value at least `p`.
