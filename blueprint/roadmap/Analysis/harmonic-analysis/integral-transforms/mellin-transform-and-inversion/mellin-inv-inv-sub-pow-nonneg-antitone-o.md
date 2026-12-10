# The inverse Mellin transform of `(s - a)^{-m}` is nonnegative, and for `a ≥ 0` decreasing and convex

**The inverse Mellin transform of `(s - a)^{-m}` is nonnegative, and for `a ≥ 0` decreasing and
convex.** Let
`m ≥ 2` be an integer and let `a < σ` be real numbers, and let

$$I(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} x^{-s}(s-a)^{-m}\,\frac{ds}{2\pi i}
  \qquad (x > 0).$$

Then `I(x) ≥ 0` for every `x > 0`. If moreover `a ≥ 0`, then `I` is decreasing (non-increasing)
and convex on `(0, ∞)`.

Here `I(x)` is Mathlib's `mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x`, a complex number, and
`0 ≤ I(x)` is the order of `ComplexOrder`: `I(x)` is real and nonnegative. Monotonicity and
convexity are stated for the real part, which is `I(x)` by the first conjunct.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 1 and its proof (p. 315), where "positive" means nonnegative.
