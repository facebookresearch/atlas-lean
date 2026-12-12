# Monotonicity of a weighted tail integral

For continuous concave curves `r ≤ s` on `[0, 1]`
and a nondecreasing weight `P` with values in `[0, 1]`,
`r(0) + ∫_{(0,∞)} P(x) Pr[Φ_r ≥ x] dx ≤ s(0) + ∫_{(0,∞)} P(x) Pr[Φ_s ≥ x] dx`.

Derived here: the inequality for an arbitrary nondecreasing weight with values in `[0, 1]` follows
by integrating the threshold comparison over the levels of `P`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Case I.1, raises one buyer's revenue curve pointwise and uses that the new value distribution stochastically dominates the old one, so the optimal revenue cannot decrease; it states no weighted inequality. Main Lemma 4 (Appendix A) states, for a regular distribution `Fᵢ` and every `p ≥ 0`, `rᵢ(0) + ∫_p^∞ (1 - Dᵢ(x)) dx = (Φᵢ⁻¹(p⁺) - p) · (1 - Dᵢ(p⁺))`. For `z > 0`, Section 2.2 defines `Φᵢ⁻¹(z) = max {x ∈ (0, ∞] : Φᵢ(x) ≤ z}` and `Dᵢ(z) = Fᵢ(Φᵢ⁻¹(z))`. Here `g(p⁺)` denotes the right limit of `g` at `p`.
