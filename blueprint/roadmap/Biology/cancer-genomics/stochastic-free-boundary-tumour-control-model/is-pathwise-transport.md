# Pathwise classical solution of a transport equation with multiplicative noise

Along a
sample path, `Y` solves `dY = F dτ + Y ∑ᵢ kᵢ dBᵢ` on `[0, 1] × [0, T]` with `Y(ρ, τ₀) = y₀(ρ)`
(`F` contains the transport term `-v ∂_ρ Y`): `Y` and `∂_ρ Y` are continuous on the rectangle and,
for every `ρ ∈ [0, 1]` and `τ ∈ [0, T]`, with `X = ∑ᵢ kᵢ Bᵢ` and the Itô correction `κ`,
`e^{-X(ρ,τ)} Y(ρ, τ) = e^{-X(ρ,τ₀)} y₀(ρ) + ∫_{τ₀}^{τ} (e^{-X} F - κ e^{-X} Y)(ρ, s) ds`.

## Sources

- S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Lemma 3.2 and its proof in the Appendix.
