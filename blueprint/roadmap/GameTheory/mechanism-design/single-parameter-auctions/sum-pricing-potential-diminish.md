# Lemma 16.3 at one price

Let `p > 0`, let each buyer `i ∈ s` have CDF value
`F_i(p) ∈ (0, 1]` and a real offset `∆_i ≤ Ψ(p, F_i)`, and let the new value be the closed form of
DIMINISH, `F̄_i(p) = p F_i(p) / (p e^{-∆_i} + (p - 1) F_i(p) (1 - e^{-∆_i}))`. Then
`∑ Ψ(p, F̄_i) = ∑ Ψ(p, F_i) - ∑ ∆_i`. In particular a negative sum raises the total.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Algorithm 3 (lines 4 and 8), Lemma 16.3 and Appendix F. The paper assigns nonnegative decrements to its buyers on `(0, ū]`. The present identity evaluates arbitrary functions at one positive price; it does not construct a law.
