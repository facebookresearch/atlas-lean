# Quarantine-route part of R₀ in the age-structured SEQIR model

`𝓡₂ = ∫₀^∞ k₂(x) U(x) e^{-γ x} ∫₀ˣ γ₁ e^{(γ - γ₁ - γ₂) y} ∫₀ʸ q₁ e^{(γ₁ + γ₂ - μ₁ - q₁) z}
∫₀ᶻ k₁(a) e^{(μ₁ + q₁) a} da dz dy dx`: the second term of Kumar and Abbas's formula (3.26) for
the basic reproduction number, the term that carries the rates `q₁` of `E → Q` and `γ₁` of
`Q → I`, written as the first term of their Eq. (3.27), where it is named `𝓡₁`.
