# Exponential elimination of the tumour

**Exponential elimination of the tumour** (Morgan, Tang and Yin, Theorem 2.7). Let the model
`M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, let the injection rate `v` and the immune source `s`
satisfy the input bound (H2) on every `(0, τ)`, `τ > 0`, with one constant `A₁`, let
`‖v(t)‖_{L^∞(S)} → 0` (`Model.InputVanishes`), let `s ≥ β` almost everywhere in `(0, τ) × Ω`
for every `τ`, with `β > 0`, and let `I₀ ≥ ι` almost everywhere in `Ω` for some `ι > 0`. Let
`X` be a global weak solution for `v` (`Model.IsGlobalWeakSolution`) whose densities are at most
a constant `C` at every time (`State.BoundedBy`). Let `γ` satisfy `I(t) ≥ γ` almost everywhere
in `Ω` for every `t ≥ t₁`, for some time `t₁`, and let `R₀ < c₂ γ`. Then there are constants
`C' > 0`, `κ > 0` and a time `τ₁` such that `‖T(t)‖_{L^∞(Ω)} ≤ C' e^{-κ t}` for every
`t ≥ τ₁`.

Here `R₀` is the upper bound of all growth coefficients in `Model.Hypotheses`, so the bound
`|r₂| ≤ R₀` of (H5) holds on every time window. With `γ_I = liminf_{t → ∞} inf_Ω I(t)`, the
condition is `R₀ < R_*` with the threshold `R_* = c₂ γ_I`, since the admissible `γ` are the
numbers below `γ_I` and possibly `γ_I` itself.

## Sources

- J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (H5), Theorem 2.7 and (12).
