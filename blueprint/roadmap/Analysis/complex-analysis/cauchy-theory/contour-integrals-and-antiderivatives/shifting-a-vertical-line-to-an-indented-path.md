# Shifting a vertical line to an indented path

Let $c < \sigma$ be real numbers, $0 < \eta$ and $0 < \eta'$. Let $\Delta$ be the path, oriented upwards, made of
the half-lines $\{c + it : t \le -\eta'\}$ and $\{c + it : t \ge \eta'\}$ and the segments
$[c - i\eta', c - \eta - i\eta']$, $[c - \eta - i\eta', c - \eta + i\eta']$ and $[c - \eta + i\eta', c + i\eta']$, and let
$R_0 = [c - \eta, \sigma] \times [-\eta', \eta']$. Let $f$ be holomorphic on the closed region
$\{s : c \le \operatorname{Re} s \le \sigma, \ |\operatorname{Im} s| \ge \eta'\}$, that is, complex differentiable within it at each
of its points, and continuous on the boundary of $R_0$; let $t \mapsto f(\sigma + it)$ be integrable on $\mathbb{R}$ and
$t \mapsto f(c + it)$ integrable on $t \le -\eta'$ and on $t \ge \eta'$; and suppose that
$\sup_{c \le x \le \sigma} |f(x \pm iT)| \to 0$ as $T \to \infty$. No integrability is asked on the part
$|\operatorname{Im} s| < \eta'$ of the line $\operatorname{Re} s = c$, where $f$ may have a pole.

**Lemma.**

$$\frac{1}{2\pi i} \int_{\sigma - i\infty}^{\sigma + i\infty} f(s) \, ds = \frac{1}{2\pi i} \int_\Delta f(s) \, ds + \frac{1}{2\pi i} \oint_{\partial R_0} f(s) \, ds.$$

## Proof

For $T > \eta'$ the boundary integrals of $f$ over $R_+ = [c, \sigma] \times [\eta', T]$ and
$R_- = [c, \sigma] \times [-T, -\eta']$ vanish by the Cauchy–Goursat theorem, and the sum of the boundary
integrals over $R_0$, $R_+$ and $R_-$ is the integral over the boundary of their union, which is the truncated
line $\operatorname{Re} s = \sigma$, $|\operatorname{Im} s| \le T$, the truncated path $\Delta$ reversed, and the horizontal
sides at $\pm T$. As $T \to \infty$ the horizontal sides tend to $0$ and the truncated integrals to the
integrals over the full line and path.

## Depends on

- [Boundary integral over a rectangle](../contour-integrals-over-rectangles/boundary-integral.md), for $\oint_{\partial R_0}$

## Proof depends on

- [Cauchy–Goursat theorem for rectangles](../contour-integrals-over-rectangles/boundary-integral-eq-zero.md)
- [Gluing rectangles along a horizontal side](../contour-integrals-over-rectangles/boundary-integral-of-bounds-horizontal-c.md)
- [Gluing rectangles along a vertical side](../contour-integrals-over-rectangles/boundary-integral-of-bounds-vertical-con.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.2 (p. 315),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): the path $\Delta$ (figure) and the passage to (3.2.1).
