# Minimum principle at an optimal dose

Let `T ≥ 0`, let `J` be a real functional on doses
and let `D⋆ ∈ 𝒰` minimise `J` over the admissible doses `𝒰` (`admissibleDoses`). Let `ψ` be
integrable on `[0, T]`, and for every `D' ∈ 𝒰` let `ε ↦ J(D⋆ + ε (D' - D⋆))` have right
derivative `∫₀ᵀ ψ(t) (D'(t) - D⋆(t)) dt` at `ε = 0`. Then for almost every `t ∈ [0, T]`:
`ψ(t) D⋆(t) ≤ ψ(t) v` for every `v ∈ [0, D_max]`, `D⋆(t) = 0` if `ψ(t) > 0`, and
`D⋆(t) = D_max` if `ψ(t) < 0`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Proposition 2.5, Corollary 2.6 and Remark 4.
