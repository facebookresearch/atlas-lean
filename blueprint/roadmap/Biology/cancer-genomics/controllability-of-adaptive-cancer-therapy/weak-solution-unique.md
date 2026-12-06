# Uniqueness of weak solutions for Hölder continuous diffusivities

**Uniqueness of weak solutions for Hölder continuous diffusivities** (Morgan, Tang and Yin,
Theorem 2.3, uniqueness). Let the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, let the
diffusivities be Hölder continuous in `(t, x)` (`Model.DiffusivityHolder`), and let the
consumption rate `k₂` be locally Lipschitz in the densities, uniformly in `(t, x)`
(`Model.ConsumptionLipschitz`). Let the injection rate `v` satisfy the input bound (H2) on
`(0, τ)` with a constant `A` (`Model.InputBound v τ A`). Then any two weak solutions `X`, `Y` on
`(0, τ)` for `v` (`Model.IsWeakSolution`) have the same densities `N`, `T`, `I`, `U` almost
everywhere in `Q = (0, τ) × Ω`.

The Lipschitz condition on `k₂` is added to the hypotheses of the printed statement, which asks
for Hölder continuous diffusivities.

## Sources

- J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Theorem 2.3.
