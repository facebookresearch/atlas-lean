# Comparison of inverse Mellin transforms for comparable measures

Let $m \ge 2$ be an integer, let $0 \le a < \sigma$, and let $\mu_1, \ldots, \mu_r$ and $\mu'_1, \ldots, \mu'_r$ be positive measures on
$(0, \infty)$ with $\int t^{-\sigma} \, d\mu_j(t) < \infty$ and $\int t^{-\sigma} \, d\mu'_j(t) < \infty$ for each $j$. Let $J$ be the function attached to
$\mu_1, \ldots, \mu_r$ by the inverse Mellin transform of a product of transforms,

$$J(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} \hat\mu_1(s)\cdots\hat\mu_r(s)\,x^{-s}(s-a)^{-m} \,\frac{ds}{2\pi i},$$

and $J'$ the one attached in the same way to $\mu'_1, \ldots, \mu'_r$. Suppose that for every $j$ and every $x \ge 0$

$$\int_0^x \mu_j((0, t])\,dt \le \int_0^x \mu'_j((0, t])\,dt.$$

Then $J(x) \le J'(x)$ for every $x > 0$.

Here the measures are measures `μ j`, `μ' j` on `ℝ` restricted to `Ioi 0`, $\hat\mu_j(s)$ is `∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j`, the
integrals of the hypothesis are lower Lebesgue integrals over `Ioc 0 x`, and $J(x) \le J'(x)$ is the order of `ComplexOrder`,
both values being real.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 3 and its proof (p. 316), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
