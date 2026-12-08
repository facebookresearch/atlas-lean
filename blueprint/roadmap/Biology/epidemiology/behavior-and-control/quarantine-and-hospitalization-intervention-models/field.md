# The SEIAQHR model with five interventions

**The SEIAQHR model with five interventions** (the source's model (2), Eqs. (2a)–(2h)). A
state `x : Fin 5 ⊕ Fin 3 → ℝ` lists the infected compartments first, `x (inl 0) = E`,
`x (inl 1) = I`, `x (inl 2) = A`, `x (inl 3) = Q`, `x (inl 4) = H`, then `x (inr 0) = S`,
`x (inr 1) = S_q`, `x (inr 2) = R`. With `λ = (1 - φ₁) β (I + η A + ρ H)` and
`θ₃ = 1 - θ₁ - θ₂`, the field is
`E' = λ S - (σ + μ + φ₂) E`, `I' = θ₁ σ E - (αᵢ + γᵢ + d + μ + φ₄) I`,
`A' = θ₂ σ E - (γₐ + μ + φ₃) A`, `Q' = (θ₃ σ + φ₂) E - (α_q + γ_q + μ) Q`,
`H' = (αᵢ + φ₄) I + φ₃ A + α_q Q - (γ_h + d + μ + φ₅) H`,
`S' = Λ - λ S - (ω + μ) S + ε S_q`, `S_q' = ω S - (ε + μ) S_q`,
`R' = (γ_h + φ₅) H + γ_q Q + γᵢ I + γₐ A - μ R`.
