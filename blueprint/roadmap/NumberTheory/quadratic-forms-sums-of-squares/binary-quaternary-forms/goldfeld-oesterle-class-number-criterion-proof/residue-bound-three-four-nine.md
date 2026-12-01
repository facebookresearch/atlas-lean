# Oesterlé's residue bound (3.4.9)

Let $\sigma > 1$, and for $x > 0$ put $L = \log x$. Then $\int_{\sigma - i\infty}^{\sigma + i\infty} x^s \bigl(\frac{s}{s - 1}\bigr)^2 (s - \tfrac12)^{-3} \frac{ds}{2\pi i}$ is real, equal to
$x (8L - 32) + \frac12 x^{1/2} (L + 8)^2$ for $x \ge 1$ and to $0$ for $x \le 1$, and for every $\varepsilon > 0$ (Oesterlé's (3.4.9))

$$\int_{\sigma - i\infty}^{\sigma + i\infty} x^s \Bigl(\frac{s}{s - 1}\Bigr)^2 (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i} \le \frac{4 x^{1 + \varepsilon}}{\varepsilon}.$$

The argument (recomputed). With $\nu$ as in [(3.4.8)](residue-bound-three-four-eight.md), the integrand is $x^s \hat\nu(s)$ times the kernel of (3.4.8), so by
[the inverse Mellin transform of a kernel times transforms](inverse-mellin-kernel-times-transforms.md) the integral is $H(y) + \int_1^\infty H(y t) \, dt$, $y = 1/x$, where $H$ is the
value of (3.4.8) at $1/y$; an antiderivative on $[1, 1/y]$ gives the value. For the bound, $g(L) = e^{-L/2} (L + 8)^2/2$ has $g(0) = 32$ and
$g'(L) = -e^{-L/2} (L + 8)(L + 4)/4 < 0$, so $\frac12 x^{1/2} (L + 8)^2 \le 32 x$ and the value is at most $8 x L \le \frac{4 x^{1 + \varepsilon}}{\varepsilon}$, as
$2 \varepsilon L \le e \varepsilon L \le e^{\varepsilon L}$.

## Proof depends on

- [Oesterlé's residue bound (3.4.8)](residue-bound-three-four-eight.md)
- [Inverse Mellin transforms of a kernel times transforms of positive measures](inverse-mellin-kernel-times-transforms.md)

## Sources

- Recomputed; Oesterlé states (3.4.9), Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.9) (p. 317), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
