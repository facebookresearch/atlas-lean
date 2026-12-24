# A non-Weierstrass point of bounded height on a Belyi curve

This node is still to be broken down. Let $Y$ be a smooth projective connected curve over
$\overline{\mathbb{Q}}$ of genus $g \ge 1$. For every finite morphism $\pi \colon Y \to
\mathbb{P}^1_{\overline{\mathbb{Q}}}$ ramified over exactly three points there is a
non-Weierstrass point $b$ of $Y$ whose
[height](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md) satisfies

$$h(b) \le 6378033 \, \frac{(\deg \pi)^5}{g}.$$

## Depends on

- [Genus of a smooth proper curve](../../jacobians-and-compactified-jacobians/jacobians-of-curves/genus.md)
- [Projective space](../../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md),
  in dimension one
- [Arakelov invariants of a curve over $\overline{\mathbb{Q}}$](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md), for the
  height and the Weierstrass points

## Proof depends on

- [Moving three points to $0$, $1$ and $\infty$](../belyi-s-theorem-polynomials-and-projective-line/exists-smul-eq-zero-one-infty.md),
  for the fractional linear transformation on the branch values
- [Branch locus of a composite](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/morphism-restrict-comp.md),
  to check that postcomposition gives a [Belyi map](../is-belyi-map.md)
- [Constant degree of a finite morphism of curves](../belyi-s-theorem-proof/degree-of-a-finite-morphism-of-curves.md)
  and [fibre rank of a composite](../../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/finrank-comp-of-finrank-eq-const.md),
  to retain $d = \deg \pi$ when postcomposing with an automorphism of degree one
- [The genus bound](../belyi-covers-and-their-models/genus-le-degree-of-riemann-hurwitz.md)
  and [the degree bound in positive genus](../belyi-covers-and-their-models/three-le-degree-of-riemann-hurwitz.md),
  for $g \le d$ and $3 \le d$ once the Riemann–Hurwitz data are supplied
- [The rational numbers $a_n$](../effective-constants-and-heights/small-rational-spec.md),
  for their distinctness, range and logarithmic heights
- [Global sections of a finite étale scheme over a separably closed field](../../../group-schemes/constant-group-schemes/finite-etale-sections-equiv-pi.md),
  for the product of fields used to count points in an unramified fibre
- [Number of Weierstrass points on a curve](number-of-weierstrass-points.md)
- [A fibre with a point outside a small set](../belyi-covers-and-their-models/exists-mem-fiber-not-mem-of-card-le.md),
  with the Weierstrass points as the excluded set
- [Height bound for points of a Belyi curve above small rational numbers](../effective-constants-and-heights/height-bound-above-small-rationals.md)
- [The inequality for the height bound](../effective-constants-and-heights/three-mul-log-two-mul-sq-mul-sq-le.md)

## Expansion

The remaining geometric inputs are:

- Realize the matrix acting on $\mathbb{P}^1(\overline{\mathbb{Q}})$ as an automorphism of the
  projective line over $\overline{\mathbb{Q}}$ with that action on points.
- Supply the Riemann–Hurwitz formula for the normalised cover $f$ and the sum of the
  ramification indices in each of the three nonempty marked fibres. The two numerical degree
  estimates take these as hypotheses.
- Identify each fibre away from $0,1,\infty$ over a $\overline{\mathbb{Q}}$-point as a finite
  étale scheme of rank $d$, and relate that rank to its number of distinct points.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, Theorem 4.5.2 and its proof, pp. 122–123.
  See Theorem 4.5.1, p. 120, for the height estimate used in (9), p. 122. For the two degree
  bounds in the language of covers of $X(2)$, see Lemma 3.2.2, p. 106, and the end of the proof
  of Proposition 3.5.1, p. 112 (not read; unverified).
