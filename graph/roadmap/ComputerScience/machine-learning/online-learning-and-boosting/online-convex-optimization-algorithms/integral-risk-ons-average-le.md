# Integral risk ons average le

Expected risk of the averaged Online Newton Step iterates:
`∫ ω, risk ℓ ν (T⁻¹ • ∑ t ∈ range T, onsIter …) ∂μ ≤ risk ℓ ν u + 2 * (1 / α + G * D) *
d * log T / T` with `d = Fintype.card ι`, `γ = min (1 / (G * D)) α / 2` and
`ε = 1 / (γ ^ 2 * D ^ 2)`, when `IsCompact K`, `Measurable (Function.uncurry ℓ)`,
`0 < α`, `0 < G`, `0 < D`, `∀ z, ConcaveOn ℝ K fun w => exp (-(α * ℓ w z))`,
`Metric.diam K ≤ D`, `∀ w ∈ K, ∀ z, |ℓ w z| ≤ M`, measurable independent `Z` with
`μ.map (Z t) = ν`, `Measurable (Function.uncurry g)`,
`∀ w ∈ K, ∀ z, ∀ v ∈ K, ℓ w z + ⟪g w z, v - w⟫ ≤ ℓ v z`, `‖g w z‖ ≤ G` on `K`,
`x0 ∈ K`, `u ∈ K` and `4 ≤ T`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9.
