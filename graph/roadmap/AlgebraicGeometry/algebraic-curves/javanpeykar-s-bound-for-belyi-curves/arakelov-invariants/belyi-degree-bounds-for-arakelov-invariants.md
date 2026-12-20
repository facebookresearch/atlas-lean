# Javanpeykar's bounds for the other Arakelov invariants of a Belyi curve

Let $X$ be a smooth projective connected curve over $\overline{\mathbb{Q}}$ of genus $g \ge 1$.
Write $d = \deg_B(X)$ for its [Belyi degree](../belyi-degree.md), the least degree of a finite
map to the projective line unramified outside $\{0,1,\infty\}$.

Use the [Arakelov invariants of $X$](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md)
from a semistable minimal regular model over the ring of integers of a number field $K$.
Each of the following quantities includes the factor $1/[K:\mathbb{Q}]$.

The Arakelov self-intersection $e(X)$ of the relative dualizing sheaf satisfies

$$
0 \le e(X) \le 3 \cdot 10^7 (g-1) d^5,
$$

the discriminant $\Delta(X)$ satisfies

$$
0 \le \Delta(X) \le 5 \cdot 10^8 g^2 d^5,
$$

and Faltings' delta invariant $\delta_{\mathrm{Fal}}(X)$ satisfies

$$
-10^8 g^2 d^5 \le \delta_{\mathrm{Fal}}(X) \le 2 \cdot 10^8 g d^5.
$$

The [bound for the Faltings height](../javanpeykar-faltings-height-bound.md) is the remaining
part of the same theorem.

## Depends on

- [Genus of a smooth proper curve](../../jacobians-and-compactified-jacobians/jacobians-of-curves/genus.md)
- [Belyi degree](../belyi-degree.md)
- [Arakelov invariants of a curve over $\overline{\mathbb{Q}}$](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md)

## Proof depends on

- [Belyi's theorem](../belyi-s-theorem-proof/belyi-s-theorem.md)
- [Riemann–Hurwitz for a Belyi map](riemann-hurwitz-for-belyi-maps.md)
- [Genus bounded by degree in the Riemann–Hurwitz count](../belyi-covers-and-their-models/genus-le-degree-of-riemann-hurwitz.md)
- [Height and Wronskian bounds at the same non-Weierstrass point](height-and-wronskian-at-one-point.md)
- [Arakelov invariants bounded by the height of a non-Weierstrass point](arakelov-invariants-and-a-non-weierstrass-point.md)
- [The constants of Javanpeykar's Theorem 1.1.1](../effective-constants-and-heights/constants-of-theorem-1-1-1.md)
- [Faltings' bounds for the self-intersection of the dualizing sheaf](../../arakelov-invariants-of-curves/faltings-self-intersection-bounds.md)

## Sources

- A. Javanpeykar, [*Polynomial bounds for Arakelov invariants of Belyi curves*](https://msp.org/ant/2014/8-1/ant-v8-n1-p04-s.pdf),
  Algebra & Number Theory 8 (2014), 89–140, §1.1, Theorem 1.1.1, pp. 89–90 (last three bounds),
  §2.3, pp. 97–98 (normalizations), and §4.6, p. 123 (proof).
