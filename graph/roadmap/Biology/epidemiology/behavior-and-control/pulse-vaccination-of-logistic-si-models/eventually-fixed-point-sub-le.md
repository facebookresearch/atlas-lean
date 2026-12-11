# Susceptibles stay away from zero when `μ > R₀`

For admissible parameters
(`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a delay kernel on `[0, h]`) with `R₀ < μ`, every solution with
`0 ≤ S, I ≤ 1` on `[-h, ∞)` eventually satisfies `S(t) ≥ p₀ - ε` for every `ε > 0`, where
`p₀ = ((μ - R₀) / μ) (1 - θ)(1 - e^{-μτ}) / (1 - (1 - θ) e^{-μτ}) > 0`
(`fixedPoint (μ - R₀) μ θ τ`, the post-pulse value of the periodic solution of
`S' = (μ - R₀) - μ S`).

## Sources

- S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007 (2007), 64870, Appendix, proof of Theorem 3 (Eqs. (A.23) and (A.24)).
