# Backward adjoint equation

`g` solves `ġ = -ℓ'(N) 𝟏ᵀ - g ∂ₓF(X, D)`, `g(T) = 0` along
`X` on `[0, T]` in integral form: each component of `s ↦ adjointRHS (X s) (D s) (g s)` is
integrable on `[0, T]` and `g(t) = ∫ₜᵀ adjointRHS (X s) (D s) (g s) ds` for `t ∈ [0, T]`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, equation (2.17).
