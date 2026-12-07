# The Euler quotient of the infected tends to the feedback model

For bounded measurable `s`,
`i`, `γ`, `β` on a finite feature measure, a measurable penalty `κ ≥ κ₀ > 0`, and `ψ'` nondecreasing
and continuous at `I(t)`, with stationary slopes `c(h)` (`c(h) = ψ'(I(t + h))` for every `h > 0`,
where `I(t + h)` is computed by the explicit Euler step under the control
`s(a) i(a_*) c(h) / κ(a, a_*)`), the difference quotient `(i(a, t + h) - i(a)) / h` of that step
tends, as `h → 0⁺`, to
`s(a) ∫_Λ (β(a, a_*) - s(a) i(a_*) ψ'(I(t)) / κ(a, a_*)) i(a_*) da_* - γ(a) i(a)`, the right-hand
side of the feedback-controlled model.

## Sources

- G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Eq. (13b) and the limit `h → 0` before it.
