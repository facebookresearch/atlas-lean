# Radial Homotopy

The *radial homotopy* of a `(k + 1)`-form `ω` centred at `a`: the `k`-form
`x ↦ ∫ t in 0..1, t ^ k • (ω (a + t • (x - a))).curryLeft (x - a)`. For `x ∈ U`, when `U` is
star-shaped about `a` and `ω` is continuous on `U`, its value at `x` on vectors `v₁, …, v_k` is
`∫ t in 0..1, t ^ k • ω (a + t • (x - a)) (x - a, v₁, …, v_k)`
(`StarConvex.radialHomotopy_apply`).
