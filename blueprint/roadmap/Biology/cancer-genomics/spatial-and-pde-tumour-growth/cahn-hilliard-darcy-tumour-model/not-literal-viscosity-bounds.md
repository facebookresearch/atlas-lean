# A bounded viscosity cannot have derivative bounded below by a positive constant

No
differentiable `ν : ℝ → ℝ` satisfies `ν_* ≤ ν(s) ≤ ν^*` and `ν'(s) ≥ ν_*` for all `s ∈ ℝ` with
`ν_* > 0`: integrating `ν' ≥ ν_*` gives `ν(s) ≥ ν(0) + ν_* s`, which exceeds `ν^*` for large `s`.
So the bounds `0 < ν_* ≤ ν, ν', ν'', ν''' ≤ ν^*` written in the source's (A2) are read as
`IsViscosity`, with the derivative bounds in absolute value.

## Sources

- M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), (A2).
