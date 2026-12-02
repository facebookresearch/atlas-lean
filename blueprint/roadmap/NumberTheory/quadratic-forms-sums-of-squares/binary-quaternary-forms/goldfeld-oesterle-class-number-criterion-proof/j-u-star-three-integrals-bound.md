# The three integrals bound the dominating integral of J(U*)

Let $d > 0$, let $R$ be a finite set of forms $q = (a, b, c)$ with $|b| \le a \le c$, $a > 0$ and $b^2 - 4ac = -d$, let $h = |R|$, let $\varphi$ be the
series of [the expansion of the dominating series](dominating-series-expansion.md) for $R$ and $U > 0$, let $M > 0$, put $\gamma(s) = M^s \Gamma(s)^2$, and let
$\sigma > 1$. Then

$$\int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \varphi(s) (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i} \le J_1 + J_2 + J_3,$$

where $J_1$, $J_2$ and $J_3$ are Oesterlé's (3.4.4)–(3.4.6), as in [Oesterlé's (3.4.3)](j-u-star-three-integrals.md), with $Q_d^{\mathrm{réd}}$ replaced by $R$:

$$J_1 = h^2 \int d^{s - 1/2} \gamma(s + \tfrac12) U^{-s} s^2 (s - \tfrac12)^{-5} \frac{ds}{2\pi i}, \qquad J_2 = \pi h \int 2^s d^{(s - 1)/2} \gamma(s + \tfrac12) \frac{s}{s - 1} \Bigl(\sum_{q \in R} a(q)^{-s}\Bigr) \zeta(2s) (s - \tfrac12)^{-3} \frac{ds}{2\pi i},$$

$$J_3 = \frac{\pi^2}{4} \frac{h^2}{\sqrt d} \int 2^{2s} \gamma(s + \tfrac12) \Bigl(\frac{s}{s - 1}\Bigr)^2 (s - \tfrac12)^{-3} \frac{ds}{2\pi i},$$

all integrals being on $\operatorname{Re} s = \sigma$.

The argument (recomputed). Each term of the expansion, multiplied by the kernel, is the kernel integral of a product of transforms of positive measures:
$\delta_{a a'}$ for $(a a')^{-s}$, the squares for $\zeta(2s)$ ([the second example](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/squares-measure-comparison.md)) and the values of $q$ for $L_q(s)$
([the transforms of the first example](../binary-quadratic-forms/reduced-form-measures-transforms.md)). By [comparing the integrals of J(U*)](j-u-star-kernel-integral-comparison.md),
replacing $\delta_{a a'}$ by $\delta_U$ (for $a a' \ge U$), the squares by their continuous measure and the values of $q$ by the measure of
[the first example](reduced-form-values-measure-comparison.md) increases each term, and the replaced terms are nonnegative. The replaced terms no longer depend
on $q'$ (nor on $q$, except through $a(q)^{-s}$ in the cross terms), so the sum over the pairs gives $h^2$ times the first, $2h \sum_q$ of the second and $h^2$
times the third, which are $J_1$, $J_2$ and $J_3$ since $d^{s - 1/2} (\sqrt d/2)^{-s} = 2^s d^{(s - 1)/2}$ and $d^{s - 1/2} (\sqrt d/2)^{-2s} = 2^{2s} d^{-1/2}$.

## Proof depends on

- [Expanding the dominating series of J(U*)](dominating-series-expansion.md)
- [Comparing the integrals of J(U*) for comparable measures](j-u-star-kernel-integral-comparison.md)
- [Comparing the squares with a continuous measure](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/squares-measure-comparison.md)
- [Transforms of the measures of the first example](../binary-quadratic-forms/reduced-form-measures-transforms.md)
- [Comparing the values of a reduced form with a continuous measure](reduced-form-values-measure-comparison.md)

## Sources

- Recomputed; it is the argument of Oesterlé's (3.4.3), Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.3)–(3.4.6) (p. 317), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
