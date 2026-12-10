# Discounted-vector formula of the two-state stochastic game

For a real number `δ`, a real
vector `v₀` on the eight outcomes and real vectors `q`, `p`, `p'` as in `transitionMatrix`,
`discountedVector δ v₀ q p p' = (1 - δ) v₀ (I₈ - δ M)⁻¹`, where `M = transitionMatrix q p p'`,
`I₈` is the identity matrix and `⁻¹` is Mathlib's matrix inverse, which is `0` for a singular
matrix.

## Sources

- M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee and M. A. Nowak, Nature Communications 14 (2023), 4153, Methods, Equation 12.
