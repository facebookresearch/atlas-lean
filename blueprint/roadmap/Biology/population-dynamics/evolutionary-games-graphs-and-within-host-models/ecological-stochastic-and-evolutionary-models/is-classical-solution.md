# Allelopathic phytoplankton model with fear: classical solutions of the diffusive model

For
every `n`, `Ω ⊆ ℝⁿ` (`ℝⁿ = EuclideanSpace ℝ (Fin n)`), `ρ : ℝⁿ → ℝ`, all real `d₁`, `d₂`, `a`, `b`,
`c`, `k`, `m` and `u, v : ℝ → ℝⁿ → ℝ`, `IsClassicalSolution Ω ρ d₁ d₂ a b c k m u v` says that
`(u, v)` is a classical solution for times `t > 0` of

`u_t = d₁ Δu + b u (1 - u - c v)`,  `v_t = d₂ Δv + v (1 / (1 + k u) - v - a u - m u v)` in `Ω`,

with zero derivative of `u` and `v` in the direction `∇ρ` on the boundary `∂Ω`: the maps
`(t, x) ↦ u(t, x), v(t, x)` are `C¹` on `(0, ∞) × Ω`; for each `t > 0`, `u(t, ·)` and `v(t, ·)` are
`C²` on `Ω` and `C¹` on its closure `Ω̄`; the two equations hold at every `t > 0` and `x ∈ Ω`, where
`Δ` is the Laplacian and `1 / 0` is read as `0`; and at every `t > 0` and `x ∈ ∂Ω` the derivatives
of `u(t, ·)` and `v(t, ·)` within `Ω̄` at `x`, applied to `∇ρ(x)`, are `0`.

The source's system (32) has the positive parameters of system (6), a fear function `k(x) ≥ 0`
subject to (33), the outward normal derivative on `∂Ω` and constant initial data; the diffusion
coefficients are positive in its Lemma 3, for the general system (30), and its Lemma 6 calls a
solution of (32) classical when `(u, v) ∈ C¹(0, T; C²(Ω))` for every `T`.

## Sources

- S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1, Section 8, system (32), conditions (33) and Lemmas 3 and 6.
