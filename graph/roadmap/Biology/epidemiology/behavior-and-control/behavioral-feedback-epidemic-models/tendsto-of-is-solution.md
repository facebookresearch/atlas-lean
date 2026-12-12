# Global convergence of the SIRS epidemic population game under perturbed best responses

Let
`C = choice Q` be the choice function of an admissible perturbation `Q`, and let the parameters
satisfy `β⃗ᵢ > 0` for all `i`, `γ > 0`, `ω > 0`, `κ > 0`, `υ > 0` and `β⃗ᵢ < β̄ < β⃗ⱼ` for some
strategies `i` and `j`. For every solution of the closed loop (`IsSolution`) with `I(0) > 0`,
`x(0)` in the simplex and `𝓑(t) ≥ 𝓑_min` for all `t ≥ 0`, for some `𝓑_min > σ`, the equation
`β⃗ ⬝ᵥ C(q̄ β⃗ + p₀) = β̄` has a unique solution `q̄`, and `q(t) → q̄`, `𝓑(t) → β̄`,
`I(t) → η (1 - σ / β̄)`, `R(t) → (1 - η) (1 - σ / β̄)` and `x(t) → C(q̄ β⃗ + p₀)`, where
`p₀ = r̄ - c̃(Ī)`. This is item 1 of
`Domains.Biology.Epidemiology.EpidemicPopulationGamePBR.convergence_and_local_rate`.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Theorem 1, with the proof in Appendix B. The source takes `β⃗₁ < ⋯ < β⃗ₙ` and `c₁ > ⋯ > cₙ` (Section I-C), `r̄ ≥ 0` (Section III), `σ < 𝓑_min < β̄ < β⃗ₙ` (Theorem 1), and initial states with `I(0) ∈ (0, 1]` and `R(0) ∈ [0, 1 - I(0)]` (Section I-C). Not stated in the cited source: the condition `β⃗ᵢ < β̄` for some `i`, without which `q̄` need not exist; the explicit sign conditions `γ > 0` and `ω > 0`; the reading of steepness with the gradient along the simplex; and dropping the orderings, the continuity of `c`, `r̄ ≥ 0`, the bound `𝓑_min < β̄`, `I(0) ≤ 1` and the conditions on `R(0)`.
