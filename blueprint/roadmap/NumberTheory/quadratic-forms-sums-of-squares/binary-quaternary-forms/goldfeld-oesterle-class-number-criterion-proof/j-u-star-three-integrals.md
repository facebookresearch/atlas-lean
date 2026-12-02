# Oesterlé's (3.4.3): $|J(U^*)| \le J_1 + J_2 + J_3$

Let $d > 0$, let $Q_d^{\mathrm{réd}}$ be the finite set of [Gauss-reduced](../binary-quadratic-forms/is-gauss-reduced.md) forms $q = (a, b, c)$ with $b^2 - 4ac = -d$,
let $h = |Q_d^{\mathrm{réd}}|$ and $a(q) = a$. Let $b_n$ and $b^0_n$ be the coefficients of

$$B(s) = \sum_{q \in Q_d^{\mathrm{réd}}} \Bigl(a(q)^{-s} + \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1},\ \gcd(m, n) = 1} q(m, n)^{-s}\Bigr) \quad\text{and}\quad \sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-s},$$

and $z_n$ those of $\zeta(2s)^2$. Let $M > 0$, $\gamma(s) = M^s \Gamma(s)^2$, and let $\Psi(s) = \sum \psi_n n^{-s}$ and $G(s) = \sum g_n n^{-s}$ satisfy Oesterlé's
condition (C1) in the form $|\psi_n n^{-1/2}| \le z_n$ and $|g_n n^{-1/2}| \le \sum_{kl = n} b_k b_l$ for $n \ge 1$. For $U \ge 1$ let
$G(U^*, s) = \sum g_n n^{-s}$ over the $n$ that are not $\lceil U\rceil$-smooth, and let $J(U^*)$ be the integral, on $\operatorname{Re} s = \sigma + \frac12$, of
[Oesterlé's fundamental identity](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md). For $\sigma > 1$ put (Oesterlé's (3.4.4)–(3.4.6))

$$J_1 = h^2 \int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) U^{-s} s^2 (s - \tfrac12)^{-5} \, \frac{ds}{2\pi i},$$

$$J_2 = \pi h \int_{\sigma - i\infty}^{\sigma + i\infty} 2^s d^{(s - 1)/2} \gamma(s + \tfrac12) \frac{s}{s - 1} \Bigl(\sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-s}\Bigr) \zeta(2s) (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i},$$

$$J_3 = \frac{\pi^2}{4} \frac{h^2}{\sqrt d} \int_{\sigma - i\infty}^{\sigma + i\infty} 2^{2s} \gamma(s + \tfrac12) \Bigl(\frac{s}{s - 1}\Bigr)^2 (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i}.$$

Then for every $U \ge 1$ and $\sigma > 1$, $|J(U^*)| \le J_1 + J_2 + J_3$ (Oesterlé's (3.4.3)).

For $-d$ a [fundamental discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md) with $d > 4$ and $K = \mathbb{Q}(\sqrt{-d})$,
$B(s) = \zeta_K(s)/\zeta(2s)$ by [$\zeta_K(s)$ and $\zeta_K(s)/\zeta(2s)$ as sums over reduced forms](zeta-over-zeta-double-reduced-forms.md), so the condition above is Oesterlé's
$\Psi(s) \ll \zeta(2s - 1)^2$ and $G(s) \ll (\zeta_K(s - 1/2)/\zeta(2s - 1))^2$; $h$ is the [Gauss class number](../kronecker-s-class-number-sums/gauss-class-number.md) $h(-d)$
by [small coefficients and the class number](small-coefficient-sum-le-class-number.md); and under his condition (C2) $G(U^*, s)$ is his $G(s) - G(U, s)$.
These identifications are not part of the statement.

Oesterlé, §3.4 (p. 317): "Compte tenu du lemme 3 et des exemples 1 et 2 de 3.3, on augmente le membre de gauche de (3.4.2)
lorsque dans l'expression de $\varphi$ l'on remplace $\zeta(2s)^2$ par $s^2 (s - \frac12)^{-2}$, $a(q)^{-s} a(q')^{-s}$ par $U^{-s}$
(pour $a(q) a(q') \ge U$), $\sum_{(m, n)} q(m, n)^{-s}$ par $\frac{\pi}{2} \frac{s}{s - 1} 2^s d^{-s/2}$ (pour chaque
$q \in Q_d^{\mathrm{réd}}$)" (he writes "membre de gauche"; it is the right side of (3.4.2) that increases).

The argument (recomputed; the comparison and summation are [the three integrals bound the dominating integral](j-u-star-three-integrals-bound.md)). By [the bound by a dominating series](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-integral-shift-kernel-nonneg-no.md),
applied with $H = G(U^*, \cdot)$, so that its integral in 1 is $J(U^*)$, and with $\Psi(s + \frac12) G(U^*, s + \frac12) = \sum c_n n^{-s}$ and $\varphi_n \ge |c_n|$ as below, and [the domination by the squared
series](../../../zeta-l-functions/dedekind-zeta-functions/norm-convolution-tail-le-convolution-squ.md), $|J(U^*)|$ is at most the integral of (3.4.2) with the $\varphi$ of the latter, whose series is
$\zeta(2s)^2 (B(s)^2 - \sum_{a(q) a(q') < U} (a(q) a(q'))^{-s})$, with $\zeta(2s) B(s) = \sum_q (a(q)^{-s} \zeta(2s) + \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}} q(m, n)^{-s})$ by
[the coprime representation numbers](../binary-quadratic-forms/zeta-mul-lseries-coprime-representation.md). [Expanding the square](dominating-series-expansion.md), $\varphi$ is a
sum of terms each of which, multiplied by $d^{s - 1/2} \gamma(s + \frac12) = d^{-1/2} M^{1/2} (dM)^s \Gamma(s + \frac12)^2$, is a product
of transforms of positive measures on $(0, \infty)$: the two copies of the image of $e^{-u} u^{-1/2} du$ under $u \mapsto u^{-1}$
for $\Gamma(s + \frac12)^2$; $\delta_{a(q) a(q')}$ for $(a(q) a(q'))^{-s}$; $\sum_{k \ge 1} \delta_{k^2}$ for $\zeta(2s)$; and $\sum_{(m, n)} \delta_{q(m, n)}$
for $\sum q(m, n)^{-s}$. Each integral is of the kind of [Lemme 3](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/mellin-inv-prod-transform-le-of-integrat.md), with $a = \frac12 \ge 0$ and $m$ the power of
$(s - \frac12)^{-1}$, so by [comparing the integrals of $J(U^*)$](j-u-star-kernel-integral-comparison.md) replacing one measure by a measure with larger integrated distribution function increases it:
$\sum_k \delta_{k^2}$ by $\delta_1$ plus the image of Lebesgue measure on $[1, \infty)$ under $t \mapsto t^2$, of transform
$s/(s - \frac12)$ ([the second example](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/squares-measure-comparison.md)); $\delta_{a(q) a(q')}$ by $\delta_U$ when $a(q) a(q') \ge U$, as
$\int_0^x \delta_{a a'}([0, t]) \, dt = (x - a a')_+ \le (x - U)_+$; and $\sum_{(m, n)} \delta_{q(m, n)}$ by the measure of
[the first example](reduced-form-values-measure-comparison.md), of transform ([its transforms](../binary-quadratic-forms/reduced-form-measures-transforms.md)) $\frac{\pi}{2} \frac{s}{s - 1} 2^s d^{-s/2}$. Each replaced integral is still nonnegative (Lemme 2), so
the at most $h^2$ terms with $a(q) a(q') \ge U$ give at most $J_1$; the $2h \sum_q$ cross terms, in which $\zeta(2s)$ and $a(q)^{-s}$ are kept,
give $J_2$, as $d^{s - 1/2} d^{-s/2} = d^{(s - 1)/2}$; and the $h^2$ products of two lattice sums give $J_3$, as
$(\frac{\pi}{2})^2 2^{2s} d^{s - 1/2} d^{-s} = \frac{\pi^2}{4} 2^{2s} d^{-1/2}$.

## Depends on

- [Gauss-reduced binary quadratic forms](../binary-quadratic-forms/is-gauss-reduced.md), for $Q_d^{\mathrm{réd}}$
- [Oesterlé's fundamental identity](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for the setting and $J(U^*)$

## Proof depends on

- [Bounding $J(U^*)$ by a dominating Dirichlet series](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-integral-shift-kernel-nonneg-no.md), for (3.4.2), applied with $H = G(U^*, \cdot)$
- [The squared series dominates $\Psi(s + \frac12) G(U^*, s + \frac12)$, coefficientwise](../../../zeta-l-functions/dedekind-zeta-functions/norm-convolution-tail-le-convolution-squ.md), for $\varphi$
- [The coprime representation numbers of a positive definite form](../binary-quadratic-forms/zeta-mul-lseries-coprime-representation.md), for $\zeta(2s) B(s)$
- [Expanding the dominating series of J(U*)](dominating-series-expansion.md), for the expansion of $\varphi$
- [The three integrals bound the dominating integral of J(U*)](j-u-star-three-integrals-bound.md), for the comparison and the summation
- [Comparing the integrals of J(U*) for comparable measures](j-u-star-kernel-integral-comparison.md), for the replacements
- [Comparing the squares with a continuous measure](../../../../Analysis/harmonic-analysis/integral-transforms/mellin-transform-and-inversion/squares-measure-comparison.md), for $\zeta(2s) \mapsto s/(s - \frac12)$
- [Comparing the values of a reduced form with a continuous measure](reduced-form-values-measure-comparison.md), for the lattice sums
- [Transforms of the measures of the first example](../binary-quadratic-forms/reduced-form-measures-transforms.md), for their transforms

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.3)–(3.4.6) (p. 317), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
