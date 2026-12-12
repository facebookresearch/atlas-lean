# Log-linear mean model of the thinned counts

**Log-linear mean model of the thinned counts** (Gerard 2020, Eq. (14)). The `G × N` matrix
`Θ̃ = (μ - e) 1_Nᵀ + B₁ X₁ᵀ + B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ + A Zᵀ + Ω`, where `Π = σ.permMatrix ℝ` is the
permutation matrix of a permutation `σ` of the samples (row `n` of `Π X₃` is `X₃ (σ n)`, by
`signal_apply`) and `e = rowMax Λ` holds the row maxima, written `max_n Λ g n` in the source, of
the added signal `Λ = B₂ X₂ᵀ + B₃ X₃ᵀ Πᵀ`.
