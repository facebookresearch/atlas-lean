# Oesterlé's residue bound (3.4.8)

Let $\sigma > 1$, and for $x > 0$ put $L = \log x$. Then $\int_{\sigma - i\infty}^{\sigma + i\infty} x^s \frac{s}{s - 1} (s - \tfrac12)^{-3} \frac{ds}{2\pi i}$ is real, equal to
$8x - \frac12 x^{1/2} (L + 4)^2$ for $x \ge 1$ and to $0$ for $x \le 1$, and (Oesterlé's (3.4.8))

$$\int_{\sigma - i\infty}^{\sigma + i\infty} x^s \frac{s}{s - 1} (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i} \le 8x.$$

The argument (recomputed). $\frac{s}{s - 1}$ is the transform of $\nu = \delta_1 + \lambda_{[1, \infty)}$, so by [the inverse Mellin transform of a kernel times transforms](inverse-mellin-kernel-times-transforms.md),
with $y = 1/x$ and $K(z) = z^{-1/2} (\log z)^2/2$ for $z \le 1$, $K(z) = 0$ for $z \ge 1$ (Lemme 1's values, [for $z \le 1$](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow-of-le-one.md) and [for $z \ge 1$](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow-of-one-le.md)), the integral is
$K(y) + \int_1^\infty K(y t) \, dt$. For $y \ge 1$ it is $0$. For $y < 1$, the antiderivative $t \mapsto y^{-1} (y t)^{1/2} ((\log y t)^2 - 4 \log y t + 8)$ of $K(y t)$ on $[1, 1/y]$
gives $K(y) + 8/y - y^{-1/2} ((\log y)^2 - 4 \log y + 8) = 8x - \frac12 x^{1/2} (L + 4)^2$.

## Proof depends on

- [Inverse Mellin transforms of a kernel times transforms of positive measures](inverse-mellin-kernel-times-transforms.md)
- [The value of Lemme 1's integral for $x \le 1$](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow-of-le-one.md)
- [The value of Lemme 1's integral for $x \ge 1$](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow-of-one-le.md)

## Sources

- Recomputed; Oesterlé states (3.4.8), Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.8) (p. 317), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
