# Derivative of the `δ`-storage function along curves

Let `Q` be an admissible
perturbation, and let `x, p : ℝ → (ι → ℝ)` have derivatives `x'` and `p'` within a set `s` at `t`,
with `x t` in the relative interior of the simplex. Then `t ↦ S(x t, p t)` has derivative
`(C(p t) - x t) ⬝ᵥ p' + DQ(x t) x' - x' ⬝ᵥ p t` within `s` at `t`, where `C = choice Q`.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section III, which states that `𝒮` is continuously differentiable and uses its derivative in (11), and Appendix B, which uses it in (28) and uses `∇ₓ𝒮(x, p) = ∇Q(x) - p` in (35); the formula `∇ₚ𝒮(x, p) = C(p) - x` is derived here.
