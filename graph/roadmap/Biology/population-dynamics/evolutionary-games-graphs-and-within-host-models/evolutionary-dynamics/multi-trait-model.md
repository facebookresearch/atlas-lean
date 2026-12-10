# Parameters of the multi-trait Darwinian population model

For `n` traits: the birth
rate `b₀` at the trait vector `0` (the maximal birth rate when `b₀ > 0`), the competition
coefficient `c₀`, and for each trait `i` the width `w i` of the birth-rate profile, the trait
sensitivity `κ i` of competition and the reference trait `u i`. The fields are arbitrary real
numbers.

Kwessi's version, Section 3.2: one species with `n` traits `Θ = (θ₁, …, θₙ)` and a vector
`U = (u₁, …, uₙ)`, with the hypotheses (H1) `b(Θ) = b₀ exp(-∑ᵢ θᵢ²/(2wᵢ²))` is the joint
distribution of the independent traits `θᵢ`, each with mean `0` and variance `wᵢ²`, and (H2)
`c_U(Θ) = c₀ exp(-∑ᵢ κᵢ(θᵢ - uᵢ))`.

## Sources

- E. Kwessi, "Information theory in a Darwinian evolution population dynamics model", arXiv:2403.05044 (2024), Section 3.2, hypotheses H1 and H2.
