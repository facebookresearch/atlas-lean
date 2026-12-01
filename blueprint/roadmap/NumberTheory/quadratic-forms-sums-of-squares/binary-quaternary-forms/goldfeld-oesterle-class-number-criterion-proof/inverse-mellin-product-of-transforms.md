# Inverse Mellin transforms of products of transforms of positive measures

Let $m \ge 2$ be an integer, let $a < \sigma$ be real numbers, and let $\mu_1, \ldots, \mu_r$ be positive measures on $(0, \infty)$
with $\int t^{-\sigma} \, d\mu_j(t) < \infty$ for each $j$. For $\operatorname{Re} s = \sigma$ put $\hat\mu_j(s) = \int t^{-s} \, d\mu_j(t)$, and for $x > 0$

$$J(x) = \int_{\sigma-i\infty}^{\sigma+i\infty} \hat\mu_1(s)\cdots\hat\mu_r(s)\,x^{-s}(s-a)^{-m} \,\frac{ds}{2\pi i}.$$

Then this integral converges absolutely,

$$J(x) = \int I(x t_1 \cdots t_r)\,d\mu_1(t_1)\cdots d\mu_r(t_r),$$

where $I$ is the inverse Mellin transform of $(s - a)^{-m}$, $J(x) \ge 0$ for every $x > 0$, and, if $a \ge 0$, $J$ is decreasing
(non-increasing) and convex on $(0, \infty)$.

Here the $\mu_j$ are measures `μ j` on $\mathbb{R}$ restricted to `Ioi 0`, $\hat\mu_j(s)$ is `∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j`, $J(x)$ is
Mathlib's `mellinInv σ (fun s => (∏ j, μ̂_j s) * ((s - a) ^ m)⁻¹) x` and $I(x)$ is `mellinInv σ (fun s => ((s - a) ^ m)⁻¹) x`.
The conjuncts are, in order: absolute convergence (for each $x > 0$), the integrability of $t \mapsto I(x t_1 \cdots t_r)$ for
the product measure together with the formula (for each $x > 0$), $0 \le J(x)$ in `ComplexOrder` (so $J(x)$ is real), and,
for $a \ge 0$, monotonicity and convexity of the real part of $J$ on $(0, \infty)$. Oesterlé prints the hypothesis as the
integrability of $t \mapsto t^\sigma$; the integrability of $t \mapsto t^{-\sigma}$ is what defines $\hat\mu_j$ on $\operatorname{Re} s = \sigma$.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 2 (p. 315), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
