# `x`-independent return rate

In the leukaemic stem cell model (`Model`: maturation speed
`ρd > 0`, net division rate `b > 0`, return rate `α(x, A)` and activation rate `ω(y)` continuous,
positive, strictly decreasing in `A` and in `y`, and tending to `0`, on `x ∈ [0, 1]` and
`A, y ≥ 0`), with `ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx`: if `α(x, 0) = a`
for all `x ∈ [0, 1]`, then `ℛ > 1` exactly when `a > b*`, where `b* = conjugateRate ρd b` is the
second root of `b exp (-b / ρd) = b* exp (-b* / ρd)` (with `b* = ρd` when `b = ρd`).

## Sources

- Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Propositions 5.1 and 5.2.
