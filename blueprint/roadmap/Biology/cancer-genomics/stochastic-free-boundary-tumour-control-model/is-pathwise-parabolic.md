# Pathwise strong solution of a radial parabolic equation with multiplicative noise

Along a
sample path, `Y` solves `dY = (D ρ⁻² ∂_ρ(ρ² ∂_ρ Y) + F) dτ + Y ∑ᵢ kᵢ dBᵢ` on `[0, T]`, with
`∂_ρ Y(0, τ) = 0`, `Y(1, τ) = y_b(τ)` and `Y(ρ, τ₀) = y₀(ρ)` (`τ₀ = 0` for an initial value,
`τ₀ = T` for a terminal value), in the sense used by the source: `Y = e^{X} 𝔜` with
`X = ∑ᵢ kᵢ Bᵢ`, where `𝔜 = e^{-X} Y` lies in the radial `W^{2,1}_p` space and, almost everywhere
on `[0, 1] × [0, T]`, `∂_τ 𝔜 = e^{-X} (D ρ⁻² ∂_ρ(ρ² ∂_ρ Y) + F) - κ 𝔜` with the Itô correction
`κ = (1/2) ∑ᵢ kᵢ²`.

## Sources

- S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Lemma 3.1 and its proof in the Appendix.
