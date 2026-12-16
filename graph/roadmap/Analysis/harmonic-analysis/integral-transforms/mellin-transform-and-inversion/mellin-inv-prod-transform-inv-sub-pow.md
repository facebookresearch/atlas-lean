# Inverse Mellin transforms of products of transforms of positive measures

Let `m ≥ 2` be
an integer, let `a < σ` be real numbers, and let `μ_1, …, μ_r` be positive measures on `(0, ∞)`
with `∫ t^{-σ} dμ_j(t) < ∞` for each `j`. For `Re s = σ` put `μ̂_j(s) = ∫ t^{-s} dμ_j(t)`, and for
`x > 0`

$$J(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} \hat\mu_1(s)\cdots\hat\mu_r(s)\,x^{-s}(s-a)^{-m}
  \,\frac{ds}{2\pi i}.$$

Then this integral converges absolutely,

$$J(x) = \int I(x t_1 \cdots t_r)\,d\mu_1(t_1)\cdots d\mu_r(t_r),$$

where `I` is the inverse Mellin transform of `(s - a)^{-m}`, `J(x) ≥ 0` for every `x > 0`, and, if
`a ≥ 0`, `J` is decreasing (non-increasing) and convex on `(0, ∞)`.

Here the `μ_j` are measures `μ j` on `ℝ` restricted to `Ioi 0`, `μ̂_j(s)` is
`∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j`, `J(x)` is Mathlib's
`mellinInv σ (fun s => (∏ j, μ̂_j s) * ((s - a) ^ m)⁻¹) x` and `I(x)` is
`mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x`. The conjuncts are, in order: absolute convergence (for
each `x > 0`), the integrability of `t ↦ I(x t_1 ⋯ t_r)` for the product measure together with the
formula (for each `x > 0`), `0 ≤ J(x)` in `ComplexOrder` (so `J(x)` is real),
and, for `a ≥ 0`, monotonicity and convexity of the real part of `J` on `(0, ∞)`. Oesterlé prints
the hypothesis as the integrability of `t ↦ t^σ`; the integrability of `t ↦ t^{-σ}` is what
defines `μ̂_j` on `Re s = σ`.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 2 (p. 315).
