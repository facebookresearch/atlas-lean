# Decay of the drug concentration

**Decay of the drug concentration** (Morgan, Tang and Yin, Lemma 2.6). Let the model `M`
satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, let the injection rate `v` and the immune source satisfy
the input bound (H2) on every `(0, τ)`, `τ > 0`, with one constant `A₁`, and let
`‖v(t)‖_{L^∞(S)} → 0` (`Model.InputVanishes`). Let `X` be a global weak solution for `v`
(`Model.IsGlobalWeakSolution`) whose densities are at most a constant `C` at every time
(`State.BoundedBy`), and let `1 ≤ p < ∞`. Then `‖U(t)‖_{L^p(Ω)} → 0` as `t → ∞`.

Of (H5) the statement takes the decay of `v`, and it takes a solution bounded uniformly in time,
as Proposition 2.4 provides.

## Sources

- J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Lemma 2.6 and (H5).
