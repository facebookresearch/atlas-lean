# Law WTo Nat

The pushforward `P.map fun ω => (W X ω).toNat`, where `ENat.toNat` sends `⊤` to `0`. When
`W.toNat` is almost everywhere measurable it is the law on `ℕ` of `W.toNat`. In the dependent
Bernoulli setting every `X_α` is measurable and `λ = E W < ∞`, so `W < ⊤` almost surely and
this is the law of `W`. Without that measurability it is not a pushforward law: Mathlib's
`Measure.map` of a map that is not almost everywhere measurable is a Dirac mass at an arbitrary
point.
