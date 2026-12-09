# Mass

Mass enclosed in the radius `r` by a spherically symmetric density `ρ`:
`m(r) = ∫₀ʳ 4π s² ρ(s) ds`. Physically `0 ≤ r` and `ρ` is integrable on `[0, r]`. Outside
that domain the value is Mathlib's interval integral (oriented for `r < 0`, and `0` when
`s ↦ 4π s² ρ(s)` is not interval-integrable between `0` and `r`) and has no physical
meaning.
