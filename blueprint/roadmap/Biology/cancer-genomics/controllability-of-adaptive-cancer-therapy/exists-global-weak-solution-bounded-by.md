# A weak solution bounded uniformly in time

**A weak solution bounded uniformly in time** (Morgan, Tang and Yin, Proposition 2.4). Let
the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, and let the injection rate `v` and the
immune source satisfy the input bound (H2) on every `(0, τ)`, `τ > 0`, with one constant `A₁`
(`Model.InputBound v τ A₁`). Then there are a global weak solution `X` for `v`
(`Model.IsGlobalWeakSolution`) and a constant `C` such that, at every time `t ≥ 0`, every density
of `X` is at most `C` almost everywhere in `Ω` (`State.BoundedBy`).

## Sources

- J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Proposition 2.4.
