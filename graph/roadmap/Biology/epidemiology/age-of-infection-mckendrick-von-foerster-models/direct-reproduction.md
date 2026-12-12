# Direct-progression part of R₀ in the age-structured SEQIR model

`𝓡₁ = ∫₀^∞ k₂(b) U(b) e^{-γ b} ∫₀ᵇ μ₁ e^{(γ - μ₁ - q₁) σ} ∫₀^σ k₁(y) e^{(μ₁ + q₁) y} dy dσ db`:
the first term of Kumar and Abbas's formula (3.26) for the basic reproduction number, the term
that carries the rate `μ₁` of `E → I`.
