# Steady states of the age-structured SEQIR model

**Steady states of the age-structured SEQIR model** (Kumar and Abbas 2020, Eq. (3.1)): age
profiles `s, e, q, i` of the susceptible, exposed, quarantined and infectious fractions, continuous
at age `0` from the right, with `s(0) = 1`, `e(0) = q(0) = i(0) = 0` and, at every age `a > 0`,
`s' = -φ s`, `e' = φ s - (μ₁ + q₁) e`, `q' = q₁ e - (γ₁ + γ₂) q`, `i' = μ₁ e + γ₁ q - γ i`, where
`φ = forceOfInfection U k₁ k₂ i`, that is `φ(a) = ∫₀^∞ k₁(a) k₂(σ) U(σ) i(σ) dσ`. The recovered
fraction is `r = 1 - s - e - q - i`.
