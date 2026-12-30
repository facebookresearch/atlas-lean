# First Chern form of a smooth metric on a complex variety

Let $X$ be a reduced, irreducible, separated scheme of finite type over $\mathbb C$, and let
$L$ be an algebraic line bundle on $X$. Write $X^{\mathrm{an}}$ and $L^{\mathrm{an}}$ for their
analytifications. No smoothness of $X$ is assumed.

Locally embed an open set $U$ of $X^{\mathrm{an}}$ as a closed analytic subset of an open ball
in $\mathbb C^r$. Smooth forms on $U$ are restrictions of smooth complex-valued forms on an
ambient neighbourhood, with two representatives identified when their restrictions to the
regular locus of $U$ agree. The operators $\partial$ and $\bar\partial$ and the wedge product
are taken on ambient representatives. Smooth functions are the forms of degree zero.

A metric assigns a continuous nonnegative function $\lVert s\rVert$ to each local holomorphic
section $s$ of $L^{\mathrm{an}}$. It commutes with restriction, has $\lVert s(x)\rVert = 0$
exactly where $s(x) = 0$, and satisfies $\lVert f s\rVert = |f|\,\lVert s\rVert$ for local
holomorphic functions $f$. Suppose the metric is smooth: $\lVert s\rVert^2$ is smooth for
every such $s$.

In the convention of Burgos Gil, Philippon and Sombra, the local expression

$$C(\bar L) = \partial\bar\partial\log\lVert s\rVert^2, \qquad
\bar L = (L,\lVert\cdot\rVert),$$

for a nowhere vanishing local section $s$ is independent of $s$ and defines a global closed
$(1,1)$-form on $X^{\mathrm{an}}$. Here $C$ denotes the authors' $c_1$; no factor of
$1/(2\pi i)$ is included in the form.

## Depends on

- [Analytic space](../../hodge-theory/complex-analytic-spaces-and-gaga/general-analytic-geometry/analytic-space.md), for the
  analytic structure on the complex points of $X$
- [Line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md),
  for the invertible sheaf $L$
- [Analytic sets](../../hodge-theory/k3-surfaces-hyperkahler-manifolds-and-kahler-cones/analytic-cycle-pairings/is-analytic-set.md), for the
  local embeddings
- [Dolbeault complex and cohomology](../../hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md),
  for the bidegrees and differential operators in the ambient ball

## Proof depends on

- [Dolbeault complex and cohomology](../../hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md),
  for the differential identities on ambient forms
- [Poincaré–Lelong formula](../../birational-geometry/l2-extension-and-currents/poincare-lelong-formula.md), for the
  logarithm of the absolute value of a nonvanishing holomorphic function in an ambient chart

## Expansion

Separate the construction of the sheaf of smooth forms, including independence of the local
embedding, from the change of holomorphic frame in the formula for $C(\bar L)$. The latter
requires treating the logarithm of the squared modulus of a holomorphic unit.

## Sources

- J. I. Burgos Gil, P. Philippon and M. Sombra, *Arithmetic geometry of toric varieties. Metrics,
  measures and heights*, Astérisque 360 (2014), [arXiv:1105.5584v3](https://arxiv.org/abs/1105.5584v3):
  conventions, p. 13; §1.1, pp. 15–16, through Definition 1.1.1 and the first Chern form
  immediately before Example 1.1.2.
