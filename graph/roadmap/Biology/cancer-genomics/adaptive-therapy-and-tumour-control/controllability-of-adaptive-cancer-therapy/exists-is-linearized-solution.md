# Linearized system at an optimal injection rate

**Linearized system at an optimal injection rate** (Morgan, Tang and Yin, Theorem 3.3). Let
the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀` with Hölder continuous diffusivities
(`Model.DiffusivityHolder`), growth coefficients `rᵢ(t, x, ·)` and consumption rate
`k₂(t, x, ·)` that are `C¹` in the state point, and a consumption rate that is locally Lipschitz
in the densities, uniformly in `(t, x)` (`Model.ConsumptionLipschitz`). Fix a horizon `t₀ > 0`,
constants `A₁ < A₀` such that the immune source satisfies the input bound (H2) on `(0, t₀)` with
the zero rate and the constant `A₁` (`Model.InputBound 0 t₀ A₁`), a weight `η` and an immune
level `b₀`. Let the rate `u` with the state `X` solve the problem (P)
(`Model.IsOptimalRate A₀ t₀ η b₀ u X`), and let `v ∈ admissibleRates Ω A₀ t₀`. Then there is a
weak solution `Y` on `(0, t₀)` of the linearized system (16)–(17) at `u` and `X` in the
direction `v`, whose drug component has the boundary flux `v H(N - a₀) + u H'(N - a₀) N̂`, with
`N̂` the normal-cell component of `Y` (`Model.IsLinearizedSolution u v t₀ X Y`).

The `C¹` conditions on `rᵢ` and `k₂` and the Lipschitz condition on `k₂` are added to the
hypotheses of the printed statement; they give the derivative of the reaction vector that the
linearized system uses.

## Sources

- J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (16), (17) and Theorem 3.3.
