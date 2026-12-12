# The updated value lies between the original value and one

Let `p > 0`,
`0 < F(p) ≤ 1` and `0 ≤ ∆ ≤ Ψ(p, F)`, and let
`F'(p) = p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))`. Then `F(p) ≤ F'(p) ≤ 1`.

The conclusion can fail outside these assumptions. At `p = 2`, `F(p) = 1/2` (potential `log 3`),
`∆ = -log 2` gives `2/7 < 1/2` and `∆ = log 6` gives `4/3 > 1`; at `p = 1/2`, `F(p) = 1`
(potential `0`), `∆ = log 4` gives `-2`.

Jin, Lu, Qi, Tang and Xiao compare the new and old monopoly quantiles (`q̄ ≤ q`) at the unchanged
monopoly price. This theorem bounds the value at any positive price satisfying its hypotheses;
it does not construct a CDF.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Algorithm 3 and Lemma 16.2 (proof in Appendix F).
