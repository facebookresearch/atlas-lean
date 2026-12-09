# Parabolic trajectory with Neumann Laplacian

For `y, yt, ly : ℝ → ℝ³ → ℝ`,
`IsParabolicTrajectory Ω T y yt ly` holds when `yt` is the weak time derivative of `y` in
`L²(Q)` (`IsWeakTimeDeriv`), `ly ∈ L²(Q)`, for almost every `t ∈ (0, T)` the slice `ly t` is the
Neumann Laplacian of `y t` (`IsNeumannLaplacian`), and `y` is continuous from `[0, T]` into
`H¹(Ω)` (`IsH1ContinuousOn`). Here `yt` plays `∂ₜy` and `ly` plays `Δy`.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 2, regularity (2.4)–(2.6) and the space `Z = H¹(0, T; H) ∩ C⁰([0, T]; V) ∩ L²(0, T; W₀)` of (2.14).
