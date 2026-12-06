# L² stability of the stochastic Galerkin system

Let `f̂_k(τ, x)`, `k = 0, …, M`, solve
`∂_τ f̂_k = ∂_x [∑_h A_kh(x) f̂_h + D(x) ∂_x f̂_k]` for `τ, x > 0`, where `A_kh = A_hk`,
`|∂_x A_kh| ≤ C_A` and `D ≥ 0` on `(0, ∞)`. Assume this regularity: `f̂_k(τ, ·)` and the flux
`∑_h A_kh f̂_h + D ∂_x f̂_k` are differentiable on `(0, ∞)`; the energy `‖f̂(τ)‖²`
(`galerkinEnergy`) is continuous at `τ = 0` from the right and has derivative
`∑_k ∫_{(0, ∞)} 2 f̂_k ∂_τ f̂_k dx` for `τ > 0`; `f̂_k²`, `f̂_k ∂_τ f̂_k`,
`∂_x f̂_k A_kh f̂_h` and `D (∂_x f̂_k)²` are integrable on `(0, ∞)`; and `f̂_k` times the flux and
`A_kh f̂_k f̂_h` tend to `0` as `x → 0⁺` and as `x → ∞`. Then
`‖f̂(τ)‖² ≤ e^((M + 1) C_A τ) ‖f̂(0)‖²` for every `τ ≥ 0`.

## Sources

- A. Medaglia et al., arXiv:2110.05814, Section 5.1, equations (29) and (30) and Theorem 5.1.
