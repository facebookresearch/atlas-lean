# Steady states of the sensitive–resistant Hahnfeldt model

Fix constant doses `u, v` (of any
sign) and a state `x` with `N₁, N₂, K > 0`. Then `x` is a steady state, `f(u, v, x) = 0`,
(`f = Params.field`) if and only if the margin `b e^α - μ - β u - γ v` is positive and `x` is the
steady state `(K̄ e^α R / (1 + R), K̄ e^α / (1 + R), K̄)` of `Params.steadyState`, with
`K̄ = (b e^α - μ - β u - γ v) ^ (3 / 2) / (d ^ (3 / 2) e^α)`, `R = (√Δ - B) / (2 A)`,
`α = (τ₁ R - τ₂) / λ₂`, `A = λ₁ τ₁`, `B = λ₂ τ₁ - λ₁ τ₂ + β₁ λ₂ u`, `C = -λ₂ τ₂` and
`Δ = B² - 4 A C`.

## Sources

- M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix, Proposition 3 (equations (2)–(6)); the order of `N̄₁, N̄₂` follows equations (5) and (6).
