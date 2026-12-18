# Eventual positive lower bound of the immune cells

**Eventual positive lower bound of the immune cells** (Morgan, Tang and Yin, the bound (12)
in the proof of Theorem 2.7). Let the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, let the
injection rate `v` and the immune source `s` satisfy the input bound (H2) on every `(0, τ)`,
`τ > 0`, with one constant `A₁`, let `‖v(t)‖_{L^∞(S)} → 0` (`Model.InputVanishes`), let
`s ≥ β` almost everywhere in `(0, τ) × Ω` for every `τ`, with `β > 0`, and let `I₀ ≥ ι`
almost everywhere in `Ω` for some `ι > 0`. Let `X` be a global weak solution for `v`
(`Model.IsGlobalWeakSolution`) whose densities are at most a constant `C` at every time
(`State.BoundedBy`). Then there are `γ > 0` and a time `t₁` such that `I(t) ≥ γ` almost
everywhere in `Ω` for every `t ≥ t₁`: `liminf_{t → ∞} inf_Ω I(t) > 0`.

## Sources

- J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (H5), Theorem 2.7 and (12).
