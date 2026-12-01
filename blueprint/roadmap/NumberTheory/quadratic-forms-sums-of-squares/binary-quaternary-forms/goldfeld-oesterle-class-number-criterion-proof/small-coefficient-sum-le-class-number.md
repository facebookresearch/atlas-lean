# Small coefficients of $\zeta_K(s)/\zeta(2s)$ and the class number

Let $-d$ be a [fundamental discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
with $d > 4$, let $h(-d)$ be the [Gauss class number](../kronecker-s-class-number-sums/gauss-class-number.md) of $-d$, let $Q_d^{\mathrm{réd}}$ be the set of
[Gauss-reduced](../binary-quadratic-forms/is-gauss-reduced.md) forms $q = (a, b, c)$ with $b^2 - 4ac = -d$, and let $b_n$ be the coefficients of

$$B(s) = \sum_{q \in Q_d^{\mathrm{réd}}} \Bigl(a(q)^{-s} + \sum_{(m, k) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1},\ \gcd(m, k) = 1} q(m, k)^{-s}\Bigr).$$

Then:

1. every integral form $ax^2 + bxy + cy^2$ with $b^2 - 4ac = -d$ is primitive, so $Q_d^{\mathrm{réd}}$ has exactly $h(-d)$ elements;
2. the coefficients satisfy

    $$\sum_{n \le \sqrt d / 2} b_n \le h(-d).$$

For $K = \mathbb{Q}(\sqrt{-d})$, $B(s) = \zeta_K(s)/\zeta(2s) = \sum_{n \ge 1} \nu_n n^{-s}$ by [$\zeta_K(s)$ and $\zeta_K(s)/\zeta(2s)$ as sums over reduced forms](zeta-over-zeta-double-reduced-forms.md) (Oesterlé's (1.3.2)), so 2 is Oesterlé's
$\sum_{n \le \sqrt d/2} \nu_n \le h$. This identification is not part of the statement.

The argument: 1 is [the reduced forms of a fundamental discriminant number its class number](reduced-forms-fundamental-discriminant-card.md), and 2 is
[the small coefficients of the reduced-forms series](reduced-forms-series-small-coefficient-sum.md).

## Depends on

- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Gauss class number of a discriminant](../kronecker-s-class-number-sums/gauss-class-number.md)
- [Gauss-reduced binary quadratic forms](../binary-quadratic-forms/is-gauss-reduced.md), for $Q_d^{\mathrm{réd}}$

## Proof depends on

- [The reduced forms of a fundamental discriminant number its class number](reduced-forms-fundamental-discriminant-card.md), for 1
- [Small coefficients of the reduced-forms series and the class number](reduced-forms-series-small-coefficient-sum.md), for 2

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.4 b) (p. 312): "On a $\sum_{n \le (\sqrt d / 2)} \nu_n \le h$ : ceci résulte de l'égalité (1.3.2) et des propriétés élémentaires des formes quadratiques réduites rappelées en 1.3", where $h$ is the class number of $K$; the cardinality of $Q_d^{\mathrm{réd}}$ (§1.3, p. 312), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
