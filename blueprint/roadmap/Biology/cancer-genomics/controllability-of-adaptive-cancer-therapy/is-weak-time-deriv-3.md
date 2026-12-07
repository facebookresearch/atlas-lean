# Weak time derivative in `L²(Q)`

For `y, yt : ℝ → ℝ³ → ℝ`, `IsWeakTimeDeriv Ω T y yt`
holds when `y` and `yt` (as functions of `(t, x)`) lie in `L²(Q)` for `spaceTimeMeasure Ω T` and
`∬_Q y ∂ₜψ = -∬_Q yt ψ` for every test function `ψ` on `(0, T) × Ω`
(`IsSpaceTimeTestFunction`).

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 2, regularity (2.4)–(2.6) (the factor `H¹(0, T; H)`).
