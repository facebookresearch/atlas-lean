# Existence of an optimal injection rate

**Existence of an optimal injection rate** (Morgan, Tang and Yin, Theorem 3.1). Let the model
`M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀` with Hölder continuous diffusivities
(`Model.DiffusivityHolder`). Fix a horizon `t₀ > 0`, constants `A₁ < A₀` such that the immune
source satisfies the input bound (H2) on `(0, t₀)` with the zero rate and the constant `A₁`
(`Model.InputBound 0 t₀ A₁`), a weight `η > 0` (the source's `λ`) and an immune level `b₀`, and
let `a₀ < ∫_Ω N₀` and `0 < b₀ < ∫_Ω I₀`. Assume (H6): some admissible rate
`v ∈ admissibleRates Ω A₀ t₀` has a weak solution on `(0, t₀)` (`Model.IsWeakSolution`) that
satisfies the mass constraints `∫_Ω N(t) ≥ a₀`, `∫_Ω I(t) ≥ b₀` on `[0, t₀]`
(`MassConstraint`). Then some admissible rate `u` with a state `X` solves the problem (P)
(`Model.IsOptimalRate A₀ t₀ η b₀ u X`).

As in the source, the level `a₀` of the switch is also the mass level of the normal cells.

## Sources

- J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Section 3, (H6), (15), (P) and Theorem 3.1.
