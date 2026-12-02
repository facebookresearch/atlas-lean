# The reduced forms of a fundamental discriminant number its class number

Let $D < 0$ be a [fundamental discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md). Then every integral form $ax^2 + bxy + cy^2$ with $b^2 - 4ac = D$ is primitive, and the set
$Q_{|D|}^{\mathrm{réd}}$ of [Gauss-reduced](../binary-quadratic-forms/is-gauss-reduced.md) such forms has exactly $h(D)$ elements, $h(D)$ being the
[Gauss class number](../kronecker-s-class-number-sums/gauss-class-number.md).

The argument (recomputed). If $g = \gcd(a, b, c)$, then $D = g^2 D'$ with $D' = (b/g)^2 - 4(a/g)(c/g) \equiv 0$ or $1 \pmod 4$, and a fundamental
$D$ admits no such factorization with $g > 1$; so every form of discriminant $D$ is primitive, the reduced forms of discriminant $D$ are the
primitive reduced ones, and the Gauss class number counts exactly those.

## Depends on

- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Gauss-reduced binary quadratic forms](../binary-quadratic-forms/is-gauss-reduced.md), for $Q_{|D|}^{\mathrm{réd}}$
- [Gauss class number of a discriminant](../kronecker-s-class-number-sums/gauss-class-number.md)

## Proof depends on

- [Fundamental discriminant](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/is-fundamental-discriminant.md), for the primitivity
- [Card primitive Reduced Forms](../card-primitive-reduced-forms.md), for the number of primitive reduced forms

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.3 (p. 312), the cardinality of $Q_d^{\mathrm{réd}}$, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
