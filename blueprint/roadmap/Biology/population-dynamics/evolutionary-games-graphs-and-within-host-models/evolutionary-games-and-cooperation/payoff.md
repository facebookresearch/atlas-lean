# Payoff of a pure strategy in the repeated prisoner's dilemma

For stage payoffs `R`, `S`,
`T`, `P`, a real `δ` and pure strategies `a` and `b`, `payoff R S T P δ a b` is
`discountedDist a b δ ⬝ᵥ (R, S, T, P)`. Here `(R, S, T, P) = payoffX R S T P` lists player I's
stage payoffs for the outcomes `CC`, `CD`, `DC`, `DD`, and
`discountedDist a b δ o = (1 - δ) ∑' t, δ ^ t v(t) o`, where `v(t) = outcomeDist a b t` is the
distribution of the outcome of round `t` when player I uses `a` and player II uses `b`, and `∑'`
is Mathlib's sum, which is `0` for a family that is not summable.

## Sources

- J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 3.3, Eq. (1), the normalized payoff `Π(S, T) = (1 - δ) ∑_{t ≥ 1} δ ^ (t - 1) π(a_t)` of `S` against `T`, with rounds counted from `1` there and from `0` here, and Section 3.1 (the stage payoffs); the form `discountedDist a b δ ⬝ᵥ payoffX R S T P` is derived here.
