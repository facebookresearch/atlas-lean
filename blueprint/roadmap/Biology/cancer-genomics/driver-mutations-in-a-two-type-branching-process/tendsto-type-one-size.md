# Limit of the type-1 population (Theorem 1)

Let `0 < l₀ < l₁ ≤ 1`, `0 < u₁` and
`0 < V₀`, let `s_{1/2} = medianSuccessTime l₀ l₁ u₁` and `α = l₀ / l₁`. Under `twoTypeLaw`, the
scaled type-1 population `e^{-l₁ (t - s_{1/2})} Z₁*(t)` (`typeOneSize l₀ l₁ u₁ V₀ t`) converges
in distribution, as `t → ∞`, to `founderSum (c_α V₀) α` under `arrivalLaw`, the sum of the points
of a Poisson process on `(0, ∞)` with `ρ̄(x, ∞) = c_α V₀ x^{-α}`, where
`c_α = founderTailConst l₀ l₁ = α l₀ l₁^{-α} Γ(α)` does not involve `u₁`: for every bounded
continuous `g : ℝ → ℝ` the expectations of `g` converge. The value `V₀` is fixed, so the
statement is the one conditional on `V₀`.

## Sources

- H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Limit theorems, Theorem 1, Eq. (3) and the display after Theorem 1.
