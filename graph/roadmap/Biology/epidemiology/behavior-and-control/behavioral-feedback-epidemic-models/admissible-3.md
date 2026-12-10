# The feedback control is admissible

Let `(s, i, r)` be a nonnegative solution of the
feedback-controlled model with kernel `β ≥ δ > 0`, penalty `κ > 0` and `ψ'` nondecreasing, and
let `ī` and `Ī` bound `i(a_*, ·)` and `I` on `[0, ∞)` (for example their peaks), with `ī`
integrable. If `δ κ(a, a_*, t) ≥ s₀(a) ī(a_*) ψ'(Ī)` for all `a_*` and `t ≥ 0`, where
`s₀ = s(·, 0)`, then at every feature `a` with `s₀(a) > 0` the susceptible density stays below
`s₀(a)`, the effective kernel `β(a, a_*) - s(a, t) i(a_*, t) ψ'(I(t)) / κ(a, a_*, t)` stays
nonnegative and `s(a, ·)` is nonincreasing on `[0, ∞)`.

## Sources

- G. Albi, L. Pareschi and M. Zanella, *Control with uncertain data of socially structured compartmental epidemic models*, J. Math. Biol. 82 (2021) 63, Proposition 1 and Eq. (14).
