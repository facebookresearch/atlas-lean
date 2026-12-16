# Error of a step map on a finite horizon

In a real seminormed space `X` (with
`‖r • v‖ = |r| ‖v‖`), let `S ⊆ X`, let
`h > 0` and `K, Cs, Cx ≥ 0`, and let `Φ, F : X → X` with `Φ p ∈ S`,
`‖F p - F q‖ ≤ K ‖p - q‖` and `‖Φ p - p - h • F p‖ ≤ Cs h²` for all `p, q ∈ S` (nothing is
assumed of `F` off `S`). Let `x : ℝ → X` be any curve, not necessarily a solution of an
equation, with `x t ∈ S` for `t ∈ [0, H]` and `‖x (t + h) - x t - h • F (x t)‖ ≤ Cx h²` whenever
`0 ≤ t` and `t + h ≤ H`. Then for every `y₀ ∈ S` and every `k : ℕ` with `k h ≤ H`,
`‖Φ^[k] y₀ - x (k h)‖ ≤ exp (K H) (‖y₀ - x 0‖ + (Cs + Cx) H h)`.
