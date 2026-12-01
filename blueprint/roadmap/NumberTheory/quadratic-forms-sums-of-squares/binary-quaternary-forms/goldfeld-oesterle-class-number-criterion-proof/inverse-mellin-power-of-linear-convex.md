# The inverse Mellin transform of $(s - a)^{-m}$ is nonnegative, and for $a \ge 0$ decreasing and convex

Let $m \ge 2$ be an integer and let $a < \sigma$ be real numbers, and let

$$I(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} x^{-s}(s-a)^{-m}\,\frac{ds}{2\pi i}
  \qquad (x > 0).$$

Then $I(x) \ge 0$ for every $x > 0$. If moreover $a \ge 0$, then $I$ is decreasing (non-increasing)
and convex on $(0, \infty)$.

Here $I(x)$ is Mathlib's `mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x`, a complex number, and
$0 \le I(x)$ is the order of `ComplexOrder`: $I(x)$ is real and nonnegative. Monotonicity and
convexity are stated for the real part, which is $I(x)$ by the first conjunct.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 1 and its proof (p. 315), where "positive" means nonnegative, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
