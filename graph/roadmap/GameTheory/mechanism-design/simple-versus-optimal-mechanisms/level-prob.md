# Mass of an upper level set

`levelProb μ Q u = μ.real {t | u < Q (max t 0)}`, with `Q`
extended to negative types by `t ↦ Q (max t 0)`. It is the real number `(μ S).toReal` for this set
`S`, so it is `0` when `μ S = ∞`. When `μ` is a probability law and `S` is measurable (for
instance when `Q` is monotone on `[0, ∞)`), it is the probability that the allocation exceeds the
level `u`. For other measures it is a mass, not a probability: for `μ = 2 δ₀`, `Q ≡ 1` and
`u = 1/2` it is `2`.
