# MPCore

The message-passing renewal equations with initially susceptible fraction `z`:
`H` is continuous on `[0, ∞)` with `H 0 = 1` and values in `[0, 1]`, and for `t ≥ 0`,
`H t = 1 - ∫ a in 0..t, transmissionDensity τ q a * (1 - z * G₁ p (H (t - a)))`,
`S t = z * G₀ p (H t)`, `R t = ∫ a in 0..t, q a * (1 - S (t - a))`,
and `I t = 1 - S t - R t`.
