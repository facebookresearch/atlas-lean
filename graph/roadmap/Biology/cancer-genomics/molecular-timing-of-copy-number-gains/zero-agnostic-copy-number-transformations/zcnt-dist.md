# ZCNT distance

**ZCNT distance** (Schmidt, Sashittal and Raphael 2023, Section 2.3.2). The zero-agnostic
copy number transformation distance `d(p, p')` between two copy number profiles
`p p' : Fin n → ℤ` is the minimum number `k` of zero-agnostic copy number events
`c_{s₁,t₁,b₁}, …, c_{s_k,t_k,b_k}`, each with `sᵢ ≤ tᵢ`, whose composition
`c_{s₁,t₁,b₁} ∘ ⋯ ∘ c_{s_k,t_k,b_k}` maps `p` to `p'`. Such a sequence always exists: by
Corollary 2 of the source, the shortest one has `½ ‖Δ(p) - Δ(p')‖₁` events, where `Δ` is the
delta map.
