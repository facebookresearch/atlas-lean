# Reduction of the product formula to one measure

Let $m \ge 2$ be an integer, let $a < \sigma$ be real numbers, let $I$ be
[the inverse Mellin transform of $(s - a)^{-m}$](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow.md) along
$\operatorname{Re} s = \sigma$, and let $\mu_1, \ldots, \mu_r$ ($r \ge 1$) be positive measures on $(0, \infty)$ with
$\int t^{-\sigma} \, d\mu_i(t) < \infty$ for each $i$. Let $J$ be the function attached to them by
[the inverse Mellin transform of a product of transforms](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-prod-transform-inv-sub-pow.md). Fix an index $j$ and put

$$K_j(y) = \int I(y t) \, d\mu_j(t) \qquad (y > 0),$$

the function attached in the same way to $\mu_j$ alone. Then, for every $x > 0$,

$$J(x) = \int K_j\Bigl(x \prod_{i \ne j} t_i\Bigr) \prod_{i \ne j} d\mu_i(t_i).$$

Oesterlé's proof of his Lemme 3 of §3.3 uses this reduction in one sentence: "Grâce au théorème de Fubini on se
ramène alors au cas où $r$ est égal à $1$" (p. 316).

The details, recomputed. By the product lemma, $J(x) = \int I(x t_1 \cdots t_r) \, d\mu_1(t_1) \cdots d\mu_r(t_r)$, with
$I \ge 0$ by [Lemme 1](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow-nonneg-antitone-o.md). The product measure on $(0, \infty)^r$ is the
product of $\mu_j$ and of the product of the $\mu_i$ with $i \ne j$, all of them $\sigma$-finite (as in the product lemma).
By Tonelli's theorem for the nonnegative function $(t_i) \mapsto I(x t_1 \cdots t_r)$, integrating first in $t_j$ gives the
formula: the inner integral is $\int I\bigl((x \prod_{i \ne j} t_i)\, t_j\bigr) \, d\mu_j(t_j) = K_j(x \prod_{i \ne j} t_i)$. For $r = 1$
the formula is $J = K_1$.

## Depends on

- [Inverse Mellin transforms of products of transforms of positive measures](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-prod-transform-inv-sub-pow.md), for $J$
- [Inverse Mellin transform of $(s - a)^{-m}$](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow.md), for $I$
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md), for the positive measures $\mu_i$

## Proof depends on

- [Inverse Mellin transforms of products of transforms of positive measures](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-prod-transform-inv-sub-pow.md), for $J$ as an integral of $I$
- [The inverse Mellin transform of $(s - a)^{-m}$ is nonnegative, and for $a \ge 0$ decreasing and convex](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-inv-sub-pow-nonneg-antitone-o.md), for $I \ge 0$
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md), for integrating first in $t_j$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, the proof of Lemme 3 (p. 316), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
