# Infectious profile of the age-structured SEQIR model

`î_h(a) = ∫₀ᵃ (μ₁ ê_h(σ) + γ₁ q̂_h(σ)) e^{γ (σ - a)} dσ`, with `ê_h = exposedProfile p k₁ h` and
`q̂_h = quarantinedProfile p k₁ h`: Kumar and Abbas's formula for the infectious fraction at age
`a` of a steady state whose force of infection is `h k₁`, divided by `h` (their Eq. (3.5)).
