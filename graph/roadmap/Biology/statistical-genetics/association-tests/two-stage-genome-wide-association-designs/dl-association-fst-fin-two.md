# Two-study association statistic

For two effects `y₀, y₁` with positive sampling
variances `v₀, v₁`, put `τ = max 0 (((y₀ - y₁)² - (v₀ + v₁)) / 2)`. The statistic is the
square of `y₀ / (v₀ + τ) + y₁ / (v₁ + τ)` divided by `(v₀ + τ)⁻¹ + (v₁ + τ)⁻¹`.
The estimate used here is evaluated in `dlEstimator_fin_two`.
