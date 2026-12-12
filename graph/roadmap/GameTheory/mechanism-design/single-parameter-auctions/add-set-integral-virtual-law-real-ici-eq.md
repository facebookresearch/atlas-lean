# Threshold identity

For a continuous concave curve `r` on `[0, 1]`, a real threshold `y` and
any maximizer `q ∈ [0, 1]` of `x ↦ r(x) - y x` on `[0, 1]`,
`r(0) + ∫_{(y,∞)} Pr[Φ ≥ x] dx = r(q) - y q` for `Φ` with law `virtualLaw r`.

Derived here through the tilted curve `r - y·id`: the threshold may be negative, the curve is any
continuous concave curve, and the right side is evaluated at any maximizer of `r(x) - y x`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1. Main Lemma 4 (Appendix A) states, for a regular distribution `Fᵢ` and every `p ≥ 0`, `rᵢ(0) + ∫_p^∞ (1 - Dᵢ(x)) dx = (Φᵢ⁻¹(p⁺) - p) · (1 - Dᵢ(p⁺))`. For `z > 0`, Section 2.2 defines `Φᵢ⁻¹(z) = max {x ∈ (0, ∞] : Φᵢ(x) ≤ z}` and `Dᵢ(z) = Fᵢ(Φᵢ⁻¹(z))`. Here `g(p⁺)` denotes the right limit of `g` at `p`. Its proof writes the right side as `rᵢ(t) - p t` at `t = 1 - Dᵢ(p⁺)`.
