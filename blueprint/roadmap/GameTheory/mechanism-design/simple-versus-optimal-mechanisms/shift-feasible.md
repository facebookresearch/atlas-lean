# A quantile cut does not decrease joint refusal

Let `r` be continuous and concave
on `[0, 1]` with `r(0) ≥ 0`, nondecreasing on `[0, a]` for `0 < a < 1`, and
`r(q) = r(a)(1 - q)/(1 - a)` on `[a, 1]`. Let `0 ≤ z ≤ a`, `s ≥ 0`, `p > 0` with `p z ≤ r(z)` and
`r(a) - s - r(z) ≤ p (a - z)`. Then
`p/(p + s) (1 - sellQuantile r p) ≤ p/(p + (s + r(z))) (1 - sellQuantile (shift r a z) p)`.
For independent buyers each side is the probability that both values are strictly below `p`
before and after the shift, respectively. Each `sellQuantile` counts sales at equality.

In inequality (21), buyer `k` has curve `rₖ` and monopoly quantile `qₖ`. Algorithm 4 chooses
its cut `zₖ`; the price satisfies `1 < p ≤ θ`, and the special buyer's accumulated mass is
`sₖ₋₁ = r₀(0) + ∑_{i<k} rᵢ(zᵢ)`. Here `a, z, p, s` are supplied subject to the stated
hypotheses instead of being determined by the algorithm.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, inequality (21) in Case II of Analysis III; there `p ∈ (1, θ]` and `z` is the cut of Algorithm 4.
