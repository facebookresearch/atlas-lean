# The cross ratio is the unique Möbius transformation sending three points to $0$, $1$, $\infty$

Let $z_1, z_2, z_3$ be pairwise distinct points of the extended complex plane $\hat{\mathbb{C}}$. Their **cross ratio** with a point $z \in \hat{\mathbb{C}}$ is the value $T(z) = [z, z_1, z_2, z_3]$ of the map $T : \hat{\mathbb{C}} \to \hat{\mathbb{C}}$ given at the three marked points by

$$T(z_1) = 0, \qquad T(z_2) = 1, \qquad T(z_3) = \infty,$$

also when one of them is $\infty$, and for $z \notin \{z_1, z_2, z_3\}$ by

$$T(z) = \frac{(z - z_1)(z_2 - z_3)}{(z - z_3)(z_2 - z_1)},$$

where, if one of the four distinct points $z, z_1, z_2, z_3$ is $\infty$, the factor of the numerator and the factor of the denominator in which it occurs are omitted.

Then $T$ is a Möbius transformation of $\hat{\mathbb{C}}$, and every Möbius transformation $g$ of $\hat{\mathbb{C}}$ with $g(z_1) = 0$, $g(z_2) = 1$ and $g(z_3) = \infty$ equals $T$.

## Depends on

- [Extended complex plane](extended-complex-plane.md)
- [A Möbius transformation is a bijection of the extended complex plane](mobius-transformation-of-the-extended-plane.md)

## Proof depends on

- [Inverse of a Möbius transformation](inverse-of-a-mobius-transformation.md)
- [A Möbius transformation is a bijection of the extended complex plane](mobius-transformation-of-the-extended-plane.md)

## Expansion

Attach closure of Möbius transformations of the extended complex plane under composition, which the proof of Proposition 3.2.10 uses through Exercise 3.6.10.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Definition 3.2.8 and Proposition 3.2.10 with its proof, §3.2, pp. 43–44.
