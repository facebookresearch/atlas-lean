# Number of Weierstrass points on a curve

Let $Y$ be a smooth projective connected curve of genus $g \ge 1$ over
$\overline{\mathbb{Q}}$. The set $W(Y)$ of Weierstrass points in $Y(\overline{\mathbb{Q}})$
is finite, with

$$
\lvert W(Y) \rvert \le g^3 - g.
$$

The count is of distinct points, not their multiplicities in the Weierstrass divisor.

## Depends on

- [Genus of a smooth proper curve](../../jacobians-and-compactified-jacobians/jacobians-of-curves/genus.md)
- [Arakelov invariants of a curve](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md),
  for the Weierstrass points

## Proof depends on

- [The divisor of the Wronskian differential](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md),
  for its effectivity and degree $g^3-g$ on a compact connected Riemann surface of genus $g$
- [Termwise comparison of finite sums](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md),
  to compare the sum of ones over the support with the sum of the positive multiplicities there

## Expansion

The degree counts zeros with multiplicity on a Riemann surface. To apply it over
$\overline{\mathbb{Q}}$, link the comparison under an embedding
$\overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$: identify the genus of the resulting
surface with $g$ and show that the map on points embeds $W(Y)$ into the support of its
Wronskian divisor.

## Sources

- A. Javanpeykar, [*Polynomial bounds for Arakelov invariants of Belyi curves*](https://msp.org/ant/2014/8-1/ant-v8-n1-p04-s.pdf),
  Algebra & Number Theory 8 (2014), 89–140, §2.1, pp. 93–95 (the Weierstrass divisor and its
  degree on p. 95), and proof of Theorem 4.5.2, p. 123 (the bound on the number of points) (not read; unverified).
