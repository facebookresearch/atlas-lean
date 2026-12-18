# Comparing the squares with a continuous measure

Let `ν = ∑_{n ≥ 1} δ_n`, where `δ_n` is
the Dirac measure at `n`, let `ν' = δ_1 + λ_{[1, ∞)}`, where `λ_{[1, ∞)}` is Lebesgue measure on
`[1, ∞)`, and let `μ` and `μ'` be the images of `ν` and `ν'` under `t ↦ t^2`. Then for every
`t > 0`

$$\nu((0, t]) \le \nu'((0, t]) \qquad\text{and}\qquad \mu((0, t]) \le \mu'((0, t]),$$

so that `∫_0^x μ((0, t]) dt ≤ ∫_0^x μ'((0, t]) dt` for every `x ≥ 0`. For `σ > 1/2` the function
`t^{-σ}` is integrable on `(0, ∞)` for `μ` and for `μ'`, and for `Re s > 1/2`

$$\hat\mu(s) = \int t^{-s}\,d\mu(t) = \zeta(2s), \qquad
  \hat\mu'(s) = \int t^{-s}\,d\mu'(t) = \frac{s}{s - 1/2}.$$

Here `ν` is `Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)`, `ν'` is
`Measure.dirac (1 : ℝ) + volume.restrict (Ici (1 : ℝ))`, the images are
`Measure.map (fun u => u ^ 2)`, the
integrals of the distribution functions are lower Lebesgue integrals over `Ioc 0 x`, and `ζ` is
Mathlib's `riemannZeta`. Oesterlé states the integrability and the transforms for `σ > 1`.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples 2) (p. 316).
