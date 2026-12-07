# Local exponential stability for the logit rule

Let `Q z = μ ∑ zᵢ log zᵢ` with `μ > 0`
(`entropyPerturbation μ`), whose choice `C` is the logit rule, and let the parameters `P` satisfy
`β⃗ᵢ > 0` for all `i`, `γ > 0`, `ω > 0`, `κ > 0`, `σ < β̄` and `β⃗ᵢ < β̄ < β⃗ⱼ` for some strategies
`i` and `j`. There are `q̄` with `β⃗ ⬝ᵥ C(q̄ β⃗ + p₀) = β̄`, where `p₀ = r̄ - c̃(Ī)`, and `υ₀ > 0`
such that, for every `υ ∈ (0, υ₀)` (the parameters `P` with `υ` replaced, the others fixed), the
equilibrium `(Ī, R̄, q̄, x̄)` with `R̄ = (1 - η) (1 - σ / β̄)` and `x̄ = C(q̄ β⃗ + p₀)` is locally
exponentially stable: there are `δ, K, α > 0` such that every solution whose distance `d(t)` to the
equilibrium, the largest of `|I(t) - Ī|`, `|R(t) - R̄|`, `|q(t) - q̄|` and the sup norm of
`x(t) - x̄`, has `d(0) < δ` satisfies `d(t) ≤ K e^{-α t} d(0)` for all `t ≥ 0`. This is item 3 of
`Domains.Biology.Epidemiology.EpidemicPopulationGamePBR.convergence_and_local_rate`.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Proposition 1, with the proof in Appendix C, stated there with the parameters of Theorem 1 (`β̄ ∈ (σ, β⃗ₙ)` and `r̄ ≥ 0`) and the orderings of Section I-C. Not stated in the cited source: the condition `β⃗ᵢ < β̄` for some `i`; the explicit sign conditions `γ > 0` and `ω > 0`; dropping the orderings and `r̄ ≥ 0`; and the explicit form of local exponential stability, with a threshold `υ₀` and constants `δ`, `K` and `α`.
