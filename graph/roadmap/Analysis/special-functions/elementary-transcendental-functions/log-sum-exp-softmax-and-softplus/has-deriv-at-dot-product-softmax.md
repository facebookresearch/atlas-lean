# Derivative of a softmax mean along a line of scores

For a nonempty finite type `ι`,
vectors `β p₀ : ι → ℝ` and `μ ≠ 0`, the function `q ↦ β ⬝ᵥ softmax ((q β + p₀) / μ)` has
derivative `(∑ i, βᵢ² sᵢ - (∑ i, βᵢ sᵢ)²) / μ` at every `q`, where `s = softmax ((q β + p₀) / μ)`.

## Sources

- derived here (the quotient rule). S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix C, use this derivative at the equilibrium planner state `q̄`, as `β⃗' d` with `dᵢ = x̄ᵢ (β⃗ᵢ - β̄) / μ`, in the linearization of their closed loop; the formula at every `q` is not stated there.
