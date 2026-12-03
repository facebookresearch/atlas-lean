# Measure Real risk ons average gt le zero one

High-probability risk for `[0, 1]` losses:
`μ.real {ω | risk ℓ ν u + 2 * (1 / α + G * D) * d * log T / T +
√(8 * log (2 / δ) / T) < risk ℓ ν (T⁻¹ • ∑ t ∈ range T, onsIter …)} ≤ δ` with
`d = Fintype.card ι`, `γ = min (1 / (G * D)) α / 2` and `ε = 1 / (γ ^ 2 * D ^ 2)`, when
`IsCompact K`, `Measurable (Function.uncurry ℓ)`, `0 < α`, `0 < G`, `0 < D`,
`∀ z, ConcaveOn ℝ K fun w => exp (-(α * ℓ w z))`, `Metric.diam K ≤ D`,
`∀ w ∈ K, ∀ z, ℓ w z ∈ Set.Icc (0 : ℝ) 1`, measurable independent `Z` with
`μ.map (Z t) = ν`, `Measurable (Function.uncurry g)`,
`ℓ w z + ⟪g w z, v - w⟫ ≤ ℓ v z` and `‖g‖ ≤ G` on `K`, `x0 ∈ K`, `u ∈ K`, `4 ≤ T`
and `0 < δ`. Elad Hazan,
*Introduction to Online Convex Optimization*, second edition, Chapter 4 and Chapter 9.
