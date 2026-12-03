# Comparison of inverse Mellin transforms for comparable measures

Let `m ≥ 2` be an
integer, let `0 ≤ a < σ`, and let `μ_1, …, μ_r` and `μ'_1, …, μ'_r` be positive measures on
`(0, ∞)` with `∫ t^{-σ} dμ_j(t) < ∞` and `∫ t^{-σ} dμ'_j(t) < ∞` for each `j`. Let `J` be the
function attached to `μ_1, …, μ_r` by the inverse Mellin transform of a product of transforms,

$$J(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} \hat\mu_1(s)\cdots\hat\mu_r(s)\,x^{-s}(s-a)^{-m}
  \,\frac{ds}{2\pi i},$$

and `J'` the one attached in the same way to `μ'_1, …, μ'_r`. Suppose that for every `j` and every
`x ≥ 0`

$$\int_0^x \mu_j((0, t])\,dt \le \int_0^x \mu'_j((0, t])\,dt.$$

Then `J(x) ≤ J'(x)` for every `x > 0`.

Here the measures are measures `μ j`, `μ' j` on `ℝ` restricted to `Ioi 0`, `μ̂_j(s)` is
`∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j`, the integrals of the hypothesis are lower Lebesgue integrals
over `Ioc 0 x`, and `J(x) ≤ J'(x)` is the order of `ComplexOrder`, both values being real.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 3 and its proof (p. 316).
