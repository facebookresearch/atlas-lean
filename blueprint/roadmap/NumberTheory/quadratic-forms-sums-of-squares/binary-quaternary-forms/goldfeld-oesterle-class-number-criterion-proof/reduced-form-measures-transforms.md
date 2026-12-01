# Transforms of the measures of the first example

Let $q(m, n) = a m^2 + b m n + c n^2$ with integers $|b| \le a \le c$ and $a > 0$, let $d = 4ac - b^2$, and let $\mu$ and $\mu'$ be the
measures of [the first example](reduced-form-values-measure-comparison.md): $\mu = \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}} \delta_{q(m, n)}$ and
$\mu' = \frac\pi2 \delta_{\sqrt d/2} + \frac{\pi}{\sqrt d} \lambda_{[\sqrt d/2, \infty)}$. For $\sigma > 1$ the function $t^{-\sigma}$ is integrable on $(0, \infty)$ for $\mu$ and for $\mu'$,
and for $\operatorname{Re} s > 1$

$$\hat\mu(s) = \int t^{-s} \, d\mu(t) = \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}} q(m, n)^{-s}, \qquad \hat\mu'(s) = \int t^{-s} \, d\mu'(t) = \frac\pi2 \frac{s}{s - 1} \Bigl(\frac{\sqrt d}{2}\Bigr)^{-s}.$$

The argument (recomputed). The integral against the sum of Dirac masses is the sum of the values $q(m, n)^{-s}$, which converges absolutely
for $\operatorname{Re} s > 1$ by [the lattice sums of a positive definite form](positive-definite-form-lattice-sums.md). For $\mu'$,
$\int t^{-s} \, d\mu' = \frac\pi2 (\frac{\sqrt d}{2})^{-s} + \frac{\pi}{\sqrt d} \int_{\sqrt d/2}^\infty t^{-s} \, dt = \frac\pi2 (\frac{\sqrt d}{2})^{-s} + \frac{\pi}{\sqrt d} \frac{(\sqrt d/2)^{1 - s}}{s - 1} = \frac\pi2 (\frac{\sqrt d}{2})^{-s} (1 + \frac{1}{s - 1})$.

## Proof depends on

- [Lattice sums of a positive definite binary form](positive-definite-form-lattice-sums.md)

## Sources

- Recomputed; Oesterlé states the transforms in his first example, Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples 1) (p. 316), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
