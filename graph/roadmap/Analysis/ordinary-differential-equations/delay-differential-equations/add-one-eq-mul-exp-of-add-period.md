# Exponent of a quasi-periodic solution of `p'(t) = -p(t) + K p(t - τ)`

Let `h > 0` and
`τ ≥ 0`, and let `p` be continuous and nowhere zero on `[0, ∞)`, with `p(s + h) = e^{γ h} p(s)`
for every `s ≥ 0` and right derivative `-p(t) + K p(t - τ)` at every `t ≥ τ`. Then
`γ + 1 = K e^{-γ τ}`: `γ` is a real root of the characteristic equation of
`p'(t) = -p(t) + K p(t - τ)`.

## Sources

- derived here (with `q(t) = e^{-γ t} p(t)`, which is `h`-periodic, the function `q(t) + K e^{-γ τ} ∫_{t-τ}^t q` is `h`-periodic with derivative `(K e^{-γ τ} - 1 - γ) q(t)`, and `∫_τ^{τ+h} q ≠ 0`).
