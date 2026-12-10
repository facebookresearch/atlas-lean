# Lower bound on the slack after a potential decrease at one price

Let
`1 < v* ≤ p ≤ γ*`, `1 < γ̄ < γ ≤ γ*`, `R(γ̄) = R(γ) + ∆` with
`∆ ≤ ∆* = (v* - 1) / (3 γ*²) κ* δ*`, `0 < κ* ≤ 1`, `0 < δ* ≤ 1/2` and `0 < F(p) ≤ 1`, and let
`F̄(p) = p F(p) / (p e^{-∆} + (p - 1) F(p) (1 - e^{-∆}))`.
If the one-buyer slack `R(γ) + Ψ(p, F) ≤ R(p) - δ*` holds, then
`γ*² ∆* / κ* ≤ γ - (F(p) + p (1 - F(p))) - (p - 1) (F̄(p) - F(p)) / (e^{Q(γ̄) - Q(γ)} - 1)`.

In DIMINISH the authors use old and new CDF values in the update interval `0 < p ≤ ū`. Here the
new value at `p` is specified by the displayed formula; it need not be in `(0, 1]`. The one-buyer
slack is assumed here; the paper derives it from its global induction hypothesis
`R(γ) + Ψ(p, {F_i}) ≤ R(p) - δ*`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.5, Lemma 22, Eq. (8), proved in Appendix H; the one-buyer slack is derived there in the proof of Lemma 36.
