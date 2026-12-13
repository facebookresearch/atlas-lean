# Continuity in time with values in `L²(Ω)`

For `y : ℝ → ℝ³ → ℝ`,
`IsL2ContinuousOn Ω T y` holds when `y t ∈ L²(Ω)` for every `t ∈ [0, T]` and
`‖y t - y t₀‖_{L²(Ω)} → 0` as `t → t₀` within `[0, T]`, for every `t₀ ∈ [0, T]`. Initial and
terminal values `y 0` and `y T` are read from this representative.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 2, regularity (2.4)–(2.6) (the factor `C⁰([0, T]; V)`, here with values in `L²(Ω)`).
