# Turing instability in the predator–prey model with fear, refuge and additional food

For the local reaction–diffusion model, let `x` be any state, `J` the Jacobian of the kinetics at
`x` (entries `aᵢⱼ`), and `d₁, d₂ > 0` the diffusion coefficients of prey and predator. Every
Fourier mode whose squared wavenumber `k²` lies strictly between the two roots
`(d₂ a₁₁ + d₁ a₂₂ ∓ √Δ) / (2 d₁ d₂)`, with `Δ = (d₂ a₁₁ + d₁ a₂₂)² - 4 d₁ d₂ det J`, of
`d₁ d₂ q² - (d₂ a₁₁ + d₁ a₂₂) q + det J` is linearly unstable, and the homogeneous mode is stable
when `tr J < 0 < det J`. When `Δ ≤ 0`, with the square root of a negative number read as `0`, the
two roots coincide and no mode qualifies.

The source states this at the coexistence state `E*` under the extra conditions that `E*` is
stable for the kinetics, `d₂ a₁₁ + d₁ a₂₂ > 0`, `Δ > 0` and `d₁ < d₂`; they make the band of
squared wavenumbers nonempty and positive and the instability diffusion-driven.

## Sources

- S. Saha, S. Pal and R. Melnik, arXiv:2310.01392v3, Theorem 3.5, Eqs. (9)–(12).
