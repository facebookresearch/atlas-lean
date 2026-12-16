# Steady states and the threshold (Proposition 5.2 of the source)

In the leukaemic stem cell
model (`Model`: maturation speed `ρd > 0`, net division rate `b > 0`, return rate `α(x, A)` and
activation rate `ω(y)` continuous, positive, strictly decreasing in `A` and in `y`, and tending to
`0`, on `x ∈ [0, 1]` and `A, y ≥ 0`), with
`ℛ = (1/ρd) ∫₀¹ α(x, 0) exp ((1/ρd) ∫₀ˣ (b - α(s, 0)) ds) dx`, zero is always a steady state; a
nonzero steady state exists if and only if `ℛ > 1`; two nonzero steady states agree; and a nonzero
steady state `(A, Ω)` has `A > 0`, `Ω > 0` on `[0, 1]` and `ℛ(A) = 1`, where
`ℛ(A) = (1/ρd) ∫₀¹ α(x, A) exp ((1/ρd) ∫₀ˣ (b - α(s, A)) ds) dx`.

## Sources

- Doumic-Jauffret, Kim and Perthame, arXiv:0909.0637 (2009), Proposition 5.2.
