# The shift step does not lower the virtual objective

Let `rᵢ` be continuous and concave on
`[0, 1]` with `rᵢ(0) ≥ 0`, nondecreasing on `[0, aᵢ]` and linear from `(aᵢ, rᵢ(aᵢ))` to `(1, 0)`,
with `0 < aᵢ < 1`, and let `0 ≤ zᵢ ≤ aᵢ`. Then
`∑ᵢ rᵢ(0) + ∫_{(0,∞)} (1 - ∏ᵢ (1 - Pr[Φᵢ ≥ x])) dx` is at most
`∑ᵢ rᵢ(zᵢ) + ∫_{(0,∞)} (1 - ∏ᵢ (1 - Pr[Φ̃ᵢ ≥ x])) dx`, where `Φᵢ` and `Φ̃ᵢ` have the virtual laws
of `rᵢ` and `shift rᵢ aᵢ zᵢ`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Lemma 8, Analysis II (Appendix C.3). The paper uses monopoly quantiles and Algorithm 4's cuts, with `r₀ + ∑ᵢ rᵢ(zᵢ) = 1`. Its separate value-one buyer (§3.1) gives equation (19) a lower integration limit of one. The old product tail minus the shifted product tail is nonnegative on `(0, ∞)`, so restricting that loss to `(1, ∞)` can only reduce it; under the endpoint normalization the full-tail inequality shown here therefore implies (19).
