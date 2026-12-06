# Transforms of the measures of the first example

Let `q(m, n) = a m² + b m n + c n²` with
integers `|b| ≤ a ≤ c` and `a > 0`, let `d = 4ac - b²`, let
`μ = ∑_{(m, n) ∈ ℤ × ℤ_{≥1}} δ_{q(m, n)}`, and let `μ'` be the sum of `(π/2) δ_{√d/2}` and of
`π/√d` times Lebesgue measure on `[√d/2, ∞)`. For
`σ > 1` the function `t^{-σ}` is integrable on `(0, ∞)` for `μ` and for `μ'`, and for `Re s > 1`

$$\hat\mu(s) = \int_{(0, \infty)} t^{-s} \, d\mu(t)
  = \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}} q(m, n)^{-s},
  \qquad \hat\mu'(s) = \int_{(0, \infty)} t^{-s} \, d\mu'(t) = \frac\pi2 \frac{s}{s - 1}
  \Bigl(\frac{\sqrt d}{2}\Bigr)^{-s}.$$

Here `n ≥ 1` is written `k + 1` for `k : ℕ`, and the measures are written as in
`MetaMathlibExt.lintegral_reducedForm_values_le`.

## Sources

- recomputed; Oesterlé states the transforms in his first example, J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples 1) (p. 316).
