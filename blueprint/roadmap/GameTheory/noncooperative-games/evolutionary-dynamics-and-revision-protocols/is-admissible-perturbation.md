# Admissible payoff perturbation

A function `Q : (ι → ℝ) → ℝ` that is `C²` on a
neighbourhood of every point of the relative interior `int 𝕏` of the simplex
(`simplexInterior`), strictly convex on `int 𝕏`, and steep: the gradient of `Q` along the simplex
(`simplexGradient`) has norm tending to `∞` as the smallest coordinate of `z ∈ int 𝕏` tends to
`0`, i.e. for every `M` there is `ε > 0` with `M ≤ ‖simplexGradient Q z‖` whenever some
coordinate of `z ∈ int 𝕏` is below `ε`. Vectors carry the sup norm.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section I-B, the admissible payoff perturbation `Q : int(𝕏) → ℝ`, twice continuously differentiable, with conditions (7a) (a positive definite Hessian on the tangent space of `𝕏`) and (7b) (steepness). Asking for strict convexity on `int 𝕏` in place of (7a), and reading the gradient in (7b) along the simplex, is not stated in the cited source.
