# Drift of the controlled SIR model

For rates `P`, a state `x = (S, I)` and control values
`w = (α, η, v)`, the drift `F(x, w) ∈ ℝ²` has the components

* `F₁ = b - (1 - α) β S I - (v + δ) S`,
* `F₂ = (1 - α) β S I - (γ + η + δ) I`.

## Sources

- C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics", arXiv:2601.20181, Section 2, the drift of (2).
