# Pathwise solution of a scalar linear equation with multiplicative noise

Along a sample
path, `y` solves `dy = f dτ + y dB_*` on `[0, T]` with `y(τ₀) = y₀`, with `B_* = ∑ᵢ rᵢ Bᵢ` and the
Itô correction `κ = (1/2) ∑ᵢ rᵢ²`: `y` is continuous on `[0, T]` and
`e^{-B_*(τ)} y(τ) = e^{-B_*(τ₀)} y₀ + ∫_{τ₀}^{τ} (e^{-B_*} f - κ e^{-B_*} y)(s) ds` for
`τ ∈ [0, T]`.

## Sources

- S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, equation (67) and Theorem 3.1.
