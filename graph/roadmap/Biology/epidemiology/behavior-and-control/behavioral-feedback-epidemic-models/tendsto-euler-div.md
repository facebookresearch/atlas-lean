# Euler quotients of a feedback solution tend to its derivatives

Let `(s, i, r)` solve
the feedback-controlled model and fix `t ≥ 0`, with bounded measurable state `s(·, t)`,
`i(·, t)`, recovery rate `γ`, kernel `β` and measurable penalty `κ(·, ·, t) ≥ κ₀ > 0` on a finite
feature measure, and `ψ'` nondecreasing and continuous at `I(t)`. For stationary slopes `c(h)` of
the short-horizon problem started from the state at time `t`, the Euler quotients
`(s(a, t + h) - s(a, t)) / h` and `(i(a, t + h) - i(a, t)) / h` tend to `∂ₜ s(a, t)` and
`∂ₜ i(a, t)` as `h → 0⁺`: the instantaneous strategy inserted in the explicit Euler steps
gives the feedback-controlled model in the limit.

## Sources

- G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eqs. (10)–(13).
