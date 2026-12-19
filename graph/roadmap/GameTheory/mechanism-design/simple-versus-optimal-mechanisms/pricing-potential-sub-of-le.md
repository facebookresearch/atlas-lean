# Subtracting `∆` from the potential at one price

Let `p > 0`, `0 < F(p) ≤ 1` and
`∆ ≤ Ψ(p, F)`, and let `F'(p) = p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))`. Then
`Ψ(p, F') = Ψ(p, F) - ∆`. The sign of `∆` is not restricted: for `∆ < 0` the potential grows.

In DIMINISH, Jin, Lu, Qi, Tang and Xiao subtract a buyer's assigned nonnegative decrement from
its CDF potential for `0 < p ≤ ū`. Here `F` and `F'` can be arbitrary functions; the case `∆ < 0`
is a pointwise extension, not an algorithm step.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Algorithm 3, lines 4 and 8 (the potential identity), and the proof of Lemma 38, Appendix I (its rearrangement).
