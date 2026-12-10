# The updated value in terms of the potential

Let `p > 0`, `0 < F(p) ≤ 1` and
`∆ ≤ Ψ(p, F)`, where `Ψ(p, F) = pricingPotential F p`, and let
`F'(p) = p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))`. Then
`F'(p) = p / (e^{Ψ(p, F) - ∆} + p - 1)`.

The decrement `∆` may be negative. In DIMINISH, Jin, Lu, Qi, Tang and Xiao subtract a buyer's
assigned nonnegative decrement from its CDF potential for `0 < p ≤ ū`; here the statement is
pointwise, for any price `p > 0` and any function `F`. It evaluates the given closed form; it does
not invert the potential, which need not be injective outside `(0, 1]`, and it does not construct
a probability law.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Algorithm 3, lines 4 and 8 (the potential identity), and the proof of Lemma 38, Appendix I (its rearrangement).
