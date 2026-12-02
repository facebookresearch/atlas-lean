# Comparing the integrals of J(U*) for comparable measures

Let $d, M > 0$, put $\gamma(s) = M^s \Gamma(s)^2$, let $m \ge 2$ be an integer and $\sigma > \frac12$, and let $\mu_1, \ldots, \mu_r$ and $\mu'_1, \ldots, \mu'_r$ be
positive measures on $(0, \infty)$ with $\int t^{-\sigma} \, d\mu_j(t) < \infty$ and $\int t^{-\sigma} \, d\mu'_j(t) < \infty$ for each $j$, such that
$\int_0^x \mu_j((0, t]) \, dt \le \int_0^x \mu'_j((0, t]) \, dt$ for every $j$ and every $x \ge 0$. Then

$$\int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \, \hat\mu_1(s) \cdots \hat\mu_r(s) \, (s - \tfrac12)^{-m} \, \frac{ds}{2\pi i} \le
\int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \, \hat\mu'_1(s) \cdots \hat\mu'_r(s) \, (s - \tfrac12)^{-m} \, \frac{ds}{2\pi i},$$

both sides being real; moreover the integrand on the left is integrable on the line and the left side is nonnegative.

The argument (recomputed). As $d^{s - 1/2} \gamma(s + \frac12) = d^{-1/2} M^{1/2} (dM)^s \, \Gamma(s + \frac12)^2$ and $\Gamma(s + \frac12)$ is the transform of the image $\mu_\Gamma$
of $e^{-u} u^{-1/2} \, du$ under $u \mapsto u^{-1}$ (for $\operatorname{Re} s > -\frac12$), each side is $d^{-1/2} M^{1/2}$ times the function $J$ attached to the
measures $\mu_\Gamma, \mu_\Gamma, \mu_1, \ldots, \mu_r$ (resp. $\mu_\Gamma, \mu_\Gamma, \mu'_1, \ldots, \mu'_r$) and $a = \frac12$, at $x = (dM)^{-1}$. So
[Lemme 3](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-prod-transform-le-of-integrat.md) compares them, the two copies of $\mu_\Gamma$ being the same on both sides, and Lemme 2 gives the integrability and the nonnegativity.

## Proof depends on

- [Comparison of inverse Mellin transforms for comparable measures](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-prod-transform-le-of-integrat.md)
- [Bounding $J(U^*)$ by a dominating Dirichlet series](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-integral-shift-kernel-nonneg-no.md), for the kernel $d^{s - 1/2} \gamma(s + \frac12)$ of $J(U^*)$

## Sources

- Recomputed; it is the comparison step of Oesterlé's (3.4.3), Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.4 (p. 317), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
