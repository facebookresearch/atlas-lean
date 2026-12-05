# The coefficients of the reduced-forms series

Let $D < -4$ be a [fundamental discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md), let $Q = Q_D^{\mathrm{réd}}$, $a(q)$ and the coefficients $b_n$ of

$$B(s) = \sum_{q \in Q} \Bigl(a(q)^{-s} + \sum_{(m, k) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1},\ \gcd(m, k) = 1} q(m, k)^{-s}\Bigr)$$

be as in [the small coefficients of the reduced-forms series](../reduced-forms-series-small-coefficient-sum.md), and let $\nu_D = |\mu| \star \chi_D$
([values and Euler product of $|\mu| \star \chi_D$](../../../../zeta-l-functions/dedekind-zeta-functions/abs-moebius-mul-kronecker-sym-values-has.md)). Then $b_n = \nu_D(n)$ for every $n \ge 1$.

The argument. The primitive pairs $(x, y)$ with $y \ne 0$ come in pairs $\pm (x, y)$ with exactly one member having $y \ge 1$, and those with
$y = 0$ are $(\pm 1, 0)$, of value $a(q)$; so $b_n$ is half the left side of
[the count of primitive representations](primitive-representations-and-square-roots.md), which is $\#\{\beta \bmod 2n : \beta^2 \equiv D \pmod{4n}\}$,
and that is $\nu_D(n)$ by [the count of square roots](square-roots-of-fundamental-discriminant-count.md).

## Depends on

- [Small coefficients of the reduced-forms series and the class number](../reduced-forms-series-small-coefficient-sum.md), for $Q$, $a(q)$ and $b_n$
- [Values and Euler product of $|\mu| \star \chi_D$](../../../../zeta-l-functions/dedekind-zeta-functions/abs-moebius-mul-kronecker-sym-values-has.md), for $\nu_D$

## Proof depends on

- [Primitive representations by the reduced forms and square roots of the discriminant](primitive-representations-and-square-roots.md)
- [Square roots of a fundamental discriminant modulo $4n$](square-roots-of-fundamental-discriminant-count.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, (1.3.2) (p. 312), whose right-hand side is $B(s)$ and whose left-hand side has the coefficients $\nu_n$, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
