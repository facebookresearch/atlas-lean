# Rate functional of the two-patch model with random switching times

For reals `ε`, `m`
and measures `μ`, `ν` on `ℝ`, let `φᵘ = logRatioFlow m u`, let `ν⁺` be the image of `ν ⊗ μ` under
`(v, s) ↦ φ⁺_s(v)`, and let `g u w s = ∫₀ˢ m (cosh (2 φᵘ_r(w)) - 1) dr`. Then
`randomSwitchingRate ε m μ ν = (∫∫ g 1 v s dμ(s) dν(v) + ∫∫ g (-1) w s dμ(s) dν⁺(w)) /
(2 ∫ s dμ(s)) - ε`, with Bochner integrals (the integral of a non-integrable function read as
`0`) and `x / 0` read as `0`.

Benaïm, Lobry, Sari and Strickler define this rate, `Δ(ε, m, μ)`, the almost sure growth rate
of their Proposition 2.12, for `m > 0`, for `μ` the law of the durations, a law on `[0, ∞)` with
finite mean and `μ {0} = 0`, for `ν` the law of `V∞⁻` and for `ν⁺` that of `V∞⁺` (their
Lemma 2.11 and equation (42)).

## Sources

- Benaïm, Lobry, Sari and Strickler (2023), equation (42) and Proposition 2.12.
