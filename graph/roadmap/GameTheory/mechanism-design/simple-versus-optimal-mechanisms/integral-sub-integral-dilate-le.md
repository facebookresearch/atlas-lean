# Lemma 14, dilation part

Let `G` be antitone and integrable on `(0, ∞)` and `ε > 0`. Then
dilating the argument by `1 + ε` lowers the integral over `(1, ∞)` by at most `ε / (1 + ε)` times
the integral over `(0, ∞)`:
`∫₁^∞ G(x) dx - ∫₁^∞ G((1 + ε) x) dx ≤ ε / (1 + ε) · ∫₀^∞ G(x) dx`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing” (arXiv:1811.00763v1), Lemma 14 (§5.2, proof in Appendix E.2), for `G = 1 - ∏ Dᵢ`; the paper then bounds `∫₀^∞ G` by a revenue bound to state `≤ 3ε`, which is not part of this theorem.
