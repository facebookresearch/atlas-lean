# Global stability of coexistence in the additional-food predator–pest model

Let
`δ̂ = δ - β ξ / (1 + α ξ)`. Suppose that `δ̂ > 0`, that `(x, y)` is a positive equilibrium
(`x, y > 0` and the field vanishes at `(x, y)`), and that
`γ < (1 + α ξ) (β + δ̂) / (β - δ̂)`. Then `(x, y)` is globally asymptotically stable for positive
initial data: it is Lyapunov stable, and every solution on `[0, ∞)` with `x(0) > 0` and
`y(0) > 0` converges to it.

The source's version: Verma, Banerjee and Parshad state the conclusion for `α > 0` (additional
food of quality `1 / α`) under `γ < (1 + α ξ) (β + δ̂) / (β - δ̂)` alone (Corollary 1), without
assuming `δ̂ > 0` or that a positive equilibrium exists. That version fails without `δ̂ > 0`: when
`δ̂ < 0` and `δ < β`, every solution with positive initial densities has `y(t) → ∞` (part 1 of
`Domains.Biology.Ecology.AdditionalFoodPredatorPest.infiniteTime_blowUp`); for instance `γ = 1/2`,
`β = 1`, `δ = 1/2`, `α = 1/2` and `ξ = 2` give `δ̂ = -1/2` and the threshold `2/3 > γ`.

## Sources

- U. Verma, A. Banerjee and R. D. Parshad, Mathematical Methods in the Applied Sciences 49 (2026), 14697–14743, arXiv:2310.17003v2, Section 2.3, Theorem 3 with `q₁ = 0`, and Section 2.4, Corollary 1.
