# Adjoint right-hand side

For a state `x`, a dose value `d` and a covector `g`
(written as `Fin n → ℝ`), the covector `ℓ'(N) 𝟏ᵀ + g ∂ₓF(x, d)` with components
`ℓ'(∑ᵢ xᵢ) + ∑ᵢ gᵢ (∂ₓF(x, d) eⱼ)ᵢ`, where `ℓ' = deriv ℓ` and `∂ₓF(x, d)` is the Fréchet
derivative at `x` of `y ↦ F(y, d) = F₀(y) + d F₁(y)`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.17).
