# Variational inequality for the infusion rate is the clipped-dose formula

Let
`M_tol ≥ 0`, `β > 0`, `a` integrable on `(0, T]` and `I* ∈ U_ad`. Then
`∫₀ᵀ (2 β I*(t) + a(t)) (v(t) - I*(t)) dt ≥ 0` for every `v ∈ U_ad` if and only if
`I*(t) = max(0, min(M_tol, -a(t) / (2 β)))` for almost every `t ∈ [0, T]`. With
`a(t) = ∫_{ℝᴺ} ∂₁Γ(I*(t), d*(t, x)) r(t, x) dx` this is the passage from the necessary condition
(53) of the source's Theorem 4.2 to the characterization (59) of Corollary 4.1.
