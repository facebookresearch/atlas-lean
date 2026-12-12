# SIRS epidemic population game with perturbed best responses: convergence and local rate

Let `C = choice Q` be the choice function of an admissible perturbation `Q`
(`IsAdmissiblePerturbation`: `C²` near the open simplex `int 𝕏`, strictly convex on it, and with
gradient along the simplex blowing up at its boundary), and consider solutions (`IsSolution`) of
the closed loop `İ = (𝓑 (1 - I - R) - σ) I`, `Ṙ = γ I - ω R`,
`q̇ = κ ((Î - I) + η (log I - log Î) + υ² (β̄ - 𝓑) + (𝓑 / γ) (R - R̂) (1 - η - R))` and
`ẋ = C(r - c(I)) - x`, where `𝓑 = β⃗ ⬝ᵥ x`, `r = q β⃗ + r̄ + c̃(I) - c̃(Ī)`, `c̃ᵢ = cᵢ - cₙ`,
`σ = γ + θ`, `ω = ψ + θ`, `η = ω / (ω + γ)`, `Ī = η (1 - σ / β̄)`, `Î = η (1 - σ / 𝓑)` and
`R̂ = (1 - η) (1 - σ / 𝓑)` (`Parameters`; `log` is `Real.log`). Assume `β⃗ᵢ > 0` for all `i`,
`γ > 0`, `ω > 0` and `κ > 0`.

1. **Global convergence.** If `υ > 0`, `β⃗ᵢ < β̄ < β⃗ⱼ` for some strategies `i` and `j`, and a
   solution has `I(0) > 0`, `x(0)` in the simplex `𝕏` and `𝓑(t) ≥ 𝓑_min` for all `t ≥ 0`, for
   some `𝓑_min > σ`, then `β̄ = β⃗ ⬝ᵥ C(q̄ β⃗ + r̄ - c̃(Ī))` has a unique solution `q̄`, and
   `q(t) → q̄`, `𝓑(t) → β̄`, `I(t) → η (1 - σ / β̄)`, `R(t) → (1 - η) (1 - σ / β̄)` and
   `x(t) → C(q̄ β⃗ + r̄ - c̃(Ī))`.
2. **Feasible and optimal designs.** If `(β*, r*, I*)` is feasible for the optimal endemic
   transmission rate problem with budget `c*` (`IsFeasible`; in particular if it attains the
   optimal rate), `r̄ = r*`, `β̄ = β*`, `υ > 0`, the costs `c` are continuous at `I*`, and a
   solution has `I(0) > 0`, `x(0) ∈ 𝕏` and `𝓑(t) ≥ 𝓑_min > σ` for all `t ≥ 0`, then
   `𝓑(t) → β*`, `I(t) → I*`, the reward `r(t) → r*`, the average reward `r(t) ⬝ᵥ x(t)` tends
   to `r* ⬝ᵥ C(r* - c̃(I*))`, and `r* ⬝ᵥ C(r* - c̃(I*)) ≤ c*`.
3. **Local rate for the logit rule.** Let `Q z = μ ∑ zᵢ log zᵢ` with `μ > 0`, whose choice is the
   logit rule. If `σ < β̄` and `β⃗ᵢ < β̄ < β⃗ⱼ` for some `i` and `j`, there are `q̄` with
   `β̄ = β⃗ ⬝ᵥ C(q̄ β⃗ + r̄ - c̃(Ī))` and `υ₀ > 0` such that, for every `υ ∈ (0, υ₀)` (the other
   parameters fixed), the equilibrium `(Ī, R̄, q̄, x̄)` with `R̄ = (1 - η) (1 - σ / β̄)` and
   `x̄ = C(q̄ β⃗ + r̄ - c̃(Ī))` is locally exponentially stable: there are `δ, K, α > 0` such that
   every solution whose distance `d(t)` to the equilibrium, the largest of `|I(t) - Ī|`,
   `|R(t) - R̄|`, `|q(t) - q̄|` and the sup norm of `x(t) - x̄`, has `d(0) < δ` satisfies
   `d(t) ≤ K e^{-α t} d(0)` for all `t ≥ 0`.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Theorem 1 (item 1), Corollary 1 and Remark 3 (2) (item 2, whose limit of the average reward is stated in Section III-A before Corollary 1), and Proposition 1 (item 3), with proofs in Appendices B and C. The source takes `β⃗₁ < ⋯ < β⃗ₙ` and `c₁ > ⋯ > cₙ` (Section I-C), `r̄ ≥ 0` (Section III), `c* > 0` (Definition 1), `σ < 𝓑_min < β̄ < β⃗ₙ` (Theorem 1), and initial states with `I(0) ∈ (0, 1]` and `R(0) ∈ [0, 1 - I(0)]` (Section I-C). Not stated in the cited source: the condition `β⃗ᵢ < β̄` for some `i`, without which `q̄` need not exist; the explicit sign conditions `γ > 0` and `ω > 0`; the reading of steepness with the gradient along the simplex; dropping the orderings, the continuity of `c` outside item 2, `r̄ ≥ 0`, `c* > 0`, the bound `𝓑_min < β̄`, `I(0) ≤ 1` and the conditions on `R(0)`; item 2 for every feasible triple; and the explicit form of local exponential stability in item 3.
