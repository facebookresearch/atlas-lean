# Inverse Mellin transforms of the kernels of (3.4.7)–(3.4.9) times transforms of positive measures

Let $\sigma > 1$, and let $G$ be one of the kernels of Oesterlé's (3.4.7), (3.4.8) and (3.4.9):

$$G(s) = s^2 (s - \tfrac12)^{-5}, \qquad G(s) = \frac{s}{s - 1} (s - \tfrac12)^{-3} \qquad\text{or}\qquad G(s) = \Bigl(\frac{s}{s - 1}\Bigr)^2 (s - \tfrac12)^{-3},$$

so that $t \mapsto G(\sigma + it)$ is integrable on $\mathbb{R}$, and for $x > 0$ let
$H(x) = \int_{\sigma - i\infty}^{\sigma + i\infty} x^{-s} G(s) \frac{ds}{2\pi i}$. Let $\mu_1, \ldots, \mu_r$ be positive measures on $(0, \infty)$ with
$\int t^{-\sigma} \, d\mu_j(t) < \infty$, and put $\hat\mu_j(s) = \int t^{-s} \, d\mu_j(t)$ on $\operatorname{Re} s = \sigma$. Then for every $x > 0$ the integral

$$J(x) = \int_{\sigma - i\infty}^{\sigma + i\infty} \hat\mu_1(s) \cdots \hat\mu_r(s) \, x^{-s} G(s) \, \frac{ds}{2\pi i}$$

converges absolutely, $t \mapsto H(x t_1 \cdots t_r)$ is integrable for $\mu_1 \otimes \cdots \otimes \mu_r$, and

$$J(x) = \int H(x t_1 \cdots t_r) \, d\mu_1(t_1) \cdots d\mu_r(t_r).$$

This is [Lemme 2](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-prod-transform-inv-sub-pow.md)'s formula with $(s - a)^{-m}$ replaced by these kernels, as Oesterlé applies it ("Utilisant le théorème de Fubini") in the proof of his Proposition 1.

The argument. Each $G$ is continuous on the line and $|G(\sigma + it)| = O(|t|^{-3})$, so it is integrable there. Since
$|x^{-s} t_1^{-s} \cdots t_r^{-s} G(s)| = x^{-\sigma} t_1^{-\sigma} \cdots t_r^{-\sigma} |G(s)|$ on the line, the function
$(t, y) \mapsto x^{-s} \prod_j t_j^{-s} G(s)$, $s = \sigma + iy$, is integrable for the product of $\mu_1 \otimes \cdots \otimes \mu_r$ and Lebesgue measure, and Fubini's theorem
exchanges the two integrals: the inner integral in $y$ is $H(x t_1 \cdots t_r)$, and the inner integrals in the $t_j$ give $\prod_j \hat\mu_j(s)$.

## Expansion

Proof prerequisites:

- [Inverse Mellin transforms of products of transforms of positive measures](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-prod-transform-inv-sub-pow.md), for the setting

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Lemme 2 (p. 315), the formula for the kernels $(s - a)^{-m}$; §3.4, (3.4.7)–(3.4.9) and the proof of Proposition 1, "Utilisant le théorème de Fubini" (p. 317), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
