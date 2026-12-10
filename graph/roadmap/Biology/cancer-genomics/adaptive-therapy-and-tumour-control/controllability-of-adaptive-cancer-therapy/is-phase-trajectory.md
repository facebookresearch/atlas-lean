# Phase-field trajectory

For `y, yt, ly : ℝ → ℝ³ → ℝ`, `IsPhaseTrajectory Ω T y yt ly`
holds when `(y, yt, ly)` is a parabolic trajectory (`IsParabolicTrajectory`), there is `C` with
`‖yt t‖_{L²(Ω)} ≤ C` and `‖ly t‖_{L²(Ω)} ≤ C` for almost every `t ∈ (0, T)`, `yt` has weak
spatial partial derivatives `Dyt i ∈ L²(Q)` (`IsWeakPartialDerivOn` for almost every time), and
`y` is continuous on `[0, T] × Ω̄`.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 2, regularity (2.5) and the space `X̃ = W^{1,∞}(0, T; H) ∩ H¹(0, T; V) ∩ L^∞(0, T; W₀) ∩ C⁰(Q̄)` of (2.11).
