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

The system is the one that the source prints, with `∂F₂/∂U` for the misprinted `∂F₁/∂U` in the
second equation of (16), taken at the state `X`. Like (16), it has no flux `∂_z dᵢ(t, x, Z) Ẑ ∇Z`,
with `Z` a density of `X` and `Ẑ` the same component of `Y`, for the change of the diffusivities
with the density. So it is the linearization of the state system (3)–(5) when the diffusivities do
not depend on the density. The theorem says only that this system has a weak solution, not that `Y`
is the derivative of the state in the direction `v`.

The `C¹` conditions on `rᵢ` and `k₂` and the Lipschitz condition on `k₂` are added to the
hypotheses of the printed statement; they give the derivative of the reaction vector that the
linearized system uses.

## Sources

- J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (16), (17) and Theorem 3.3.
