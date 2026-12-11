# Variational inequality at a minimiser

Let `J` be a real functional on doses and let
`D⋆ ∈ 𝒰` minimise `J` over the admissible doses `𝒰` (`admissibleDoses`). Let `ψ` be a function
such that, for every `D' ∈ 𝒰`, the map `ε ↦ J(D⋆ + ε (D' - D⋆))` has right derivative
`∫₀ᵀ ψ(t) (D'(t) - D⋆(t)) dt` at `ε = 0`. Then `∫₀ᵀ ψ(t) (D'(t) - D⋆(t)) dt ≥ 0` for every
`D' ∈ 𝒰`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Corollary 2.6.
