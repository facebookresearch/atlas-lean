# Monotonicity at a threshold

For continuous concave curves `r ≤ s` on `[0, 1]` and every
real `y`, `r(0) + ∫_{(y,∞)} Pr[Φ_r ≥ x] dx ≤ s(0) + ∫_{(y,∞)} Pr[Φ_s ≥ x] dx`.

Derived here from the threshold identity: each side is the maximum of `x ↦ r(x) - y x`, resp.
`x ↦ s(x) - y x`, on `[0, 1]`, and that maximum grows with the curve. The threshold may be negative.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1. Main Lemma 4 (Appendix A) states, for a regular distribution `Fᵢ` and every `p ≥ 0`, `rᵢ(0) + ∫_p^∞ (1 - Dᵢ(x)) dx = (Φᵢ⁻¹(p⁺) - p) · (1 - Dᵢ(p⁺))`. For `z > 0`, Section 2.2 defines `Φᵢ⁻¹(z) = max {x ∈ (0, ∞] : Φᵢ(x) ≤ z}` and `Dᵢ(z) = Fᵢ(Φᵢ⁻¹(z))`. Here `g(p⁺)` denotes the right limit of `g` at `p`. It compares no two curves.
