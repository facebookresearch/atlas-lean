# Convergence on a finite horizon from bounded fitness

Let `f` be continuous and let `x`
solve the replicator equation for `f` with `x 0` in the simplex. Let `0 ≤ K`, `0 ≤ G` and
`h₀ G ≤ 1`, and suppose that for all `p, q` in the simplex `|f p i| ≤ G` for every `i`,
`‖field f p‖ ≤ M` and `‖field f p - field f q‖ ≤ K ‖p - q‖`. Let steps `h m ∈ (0, h₀]` tend to
`0` and starts `y₀ m` in the simplex satisfy `‖y₀ m - x 0‖ → 0`. Then for every `ε > 0`, for all
large `m`, every `k : ℕ` with `k h m ≤ H` has `‖(expStep f (h m))^[k] (y₀ m) - x (k h m)‖ ≤ ε`.
