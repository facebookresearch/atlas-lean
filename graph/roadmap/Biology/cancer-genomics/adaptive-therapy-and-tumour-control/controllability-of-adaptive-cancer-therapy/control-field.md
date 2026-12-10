# Control field

The part of the model multiplying the dose,
`F₁(X)ᵢ = -rᵢ (1 - N/K) (2 dᴵᵢ / D_max) Xᵢ + ∑ⱼ (Aᴵᵢⱼ / D_max) Xⱼ` with `N = ∑ⱼ Xⱼ`; Lean's
`x / 0 = 0` applies to `N/K` and to the divisions by `D_max`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.1).
