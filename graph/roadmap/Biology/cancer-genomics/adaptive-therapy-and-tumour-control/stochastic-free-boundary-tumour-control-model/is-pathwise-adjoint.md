# Pathwise solution of the stochastic adjoint system

Along the sample path `B`, on the
horizon `T` with exponent `p`, for the state `S` (radial velocity `u*`, transport velocity `v*`)
and the cost data `W`, the adjoint `Z` solves the backward system with zero terminal data at `T`:
`dz_c = (-D₁ ρ⁻² ∂_ρ(ρ² ∂_ρ z_c) + u*(1, τ) ρ ∂_ρ z_c + 3 u*(1, τ) z_c + z_c ∑ᵢ (h¹ᵢ)² - f*) dτ
  - z_c ∑ᵢ h¹ᵢ dBᵢ`, `∂_ρ z_c(0, τ) = z_c(1, τ) = 0`, and likewise `z_w` with `D₂`, `h²` and `g*`;
`dz_p + v* ∂_ρ z_p dτ + ρ⁻² ∂_ρ(ρ² v*) z_p dτ = -z_p ∑ᵢ h³ᵢ dBᵢ + z_p ∑ᵢ (h³ᵢ)² dτ
  - (coupling in p + λ₁ p*) dτ`, likewise `z_q` with `h⁴` and `λ₂ q*`, and `z_a` with `h⁵` and no
cost term; and `dz_η = -z_η dB_* + z_η ∑ᵢ rᵢ² dτ - h* dτ`. The multiplicative noise
`-Y ∑ᵢ kᵢ dBᵢ` is read with the same Itô rule as in the state system (`Y = e^{-∑ᵢ kᵢ Bᵢ} 𝔜`).

## Sources

- S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Section 4.1, equations (70)–(82), and Theorem 4.2 with its proof.
