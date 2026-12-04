# Drift field

The dose-free part of the model,
`F₀(X)ᵢ = rᵢ (1 - N/K) Xᵢ - dᵀᵢ Xᵢ + ∑ⱼ Aᵢⱼ Xⱼ` with `N = ∑ⱼ Xⱼ`; Lean's `x / 0 = 0` makes
`1 - N/K = 1` when `K = 0`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.1).
