# Oesterlé's residue bound (3.4.7)

Let $\sigma > \frac12$, and for $x > 0$ put $L = \log x$. Then $\int_{\sigma - i\infty}^{\sigma + i\infty} x^s s^2 (s - \tfrac12)^{-5} \frac{ds}{2\pi i}$ is real, equal to
$x^{1/2} (\frac{L^2}{2} + \frac{L^3}{6} + \frac{L^4}{96})$ for $x \ge 1$ and to $0$ for $x \le 1$, and (Oesterlé's (3.4.7))

$$\int_{\sigma - i\infty}^{\sigma + i\infty} x^s s^2 (s - \tfrac12)^{-5} \, \frac{ds}{2\pi i} \le \frac{x^{1/2} L^2 (L + 8)^2}{96}.$$

The argument (recomputed). As $s^2 = (s - \frac12)^2 + (s - \frac12) + \frac14$, the integrand is $x^s$ times $(s - \frac12)^{-3} + (s - \frac12)^{-4} + \frac14 (s - \frac12)^{-5}$, and
Lemme 1's values ([for $x \le 1$](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow-of-le-one.md) and [for $x \ge 1$](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow-of-one-le.md), in the variable $1/x$) evaluate each term: $\int x^s (s - \frac12)^{-m} \frac{ds}{2\pi i} = x^{1/2} L^{m - 1}/(m - 1)!$ for $x \ge 1$ and $0$ for $x \le 1$. The bound
is $x^{1/2} (\frac{L^4}{96} + \frac{L^3}{6} + \frac{2 L^2}{3})$, which exceeds the value by $\frac16 x^{1/2} L^2 \ge 0$ for $x \ge 1$, and is $\ge 0$ for $x \le 1$.

## Proof depends on

- [The value of Lemme 1's integral for $x \le 1$](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow-of-le-one.md)
- [The value of Lemme 1's integral for $x \ge 1$](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow-of-one-le.md)

## Sources

- Recomputed; Oesterlé states (3.4.7) with "en utilisant le théorème des résidus", Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.7) (p. 317), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
