# The Wronskian divisor of a pointed Belyi curve at complex embeddings

Let $K$ be a number field, $C$ a smooth projective geometrically connected curve over $K$
of genus $g\ge 1$, and $f\colon C\to\mathbb P^1_K$ a Belyi map of degree $d$. Suppose $C$ has
a regular semistable model over the ring of integers of $K$ and $b\in C(K)$ gives a section.
Let $W$ be the Weierstrass divisor of $C$, the zero divisor of the Wronskian of a basis of
regular differentials.

For every embedding $\sigma\colon K\hookrightarrow\mathbb C$, let $C_\sigma$ denote the compact
Riemann surface of the base change of $C$ along $\sigma$.
The divisor on $C_\sigma$ obtained from $W$ is the zero divisor of the analytic Wronskian on
$C_\sigma$. In particular, if $b$ is not a Weierstrass point, then for every such $\sigma$
the Wronskian is nonzero at the complex point $b_\sigma$.

## Depends on

- [Belyi map](../is-belyi-map.md)
- [Genus of a smooth proper curve](../../jacobians-and-compactified-jacobians/jacobians-of-curves/genus.md)
- [Genus of a compact Riemann surface](../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)
- [Map on complex points](../../../hodge-theory/complex-analytic-spaces-and-gaga/complex-analytification/map.md)
- [Semistable models and the Wronskian divisor](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md)

## Proof depends on

- [Base-change map for the cohomology of curves](../../divisors-line-bundles-and-cohomology-of-curves/native-cohomology-base-change.md)
- [Canonical differentials on a smooth projective curve](canonical-differentials-on-a-curve.md)
- [Holomorphic coordinates from uniformizers](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/is-holomorphic-atlas.md)
- [Analyticity of regular functions in these coordinates](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/analytic-at-chart-read.md)
- [Analytic realization of a smooth proper scheme](../../../hodge-theory/complex-analytic-spaces-and-gaga/coherent-hypercohomology-gaga/smooth-proper-analytic-realization.md)
- [Exactness of analytic pullback](../../../hodge-theory/complex-analytic-spaces-and-gaga/coherent-hypercohomology-gaga/analytic-pullback-preserves-finite-limit.md)
- [Algebraic and analytic coherent cohomology comparison](../../../hodge-theory/complex-analytic-spaces-and-gaga/coherent-hypercohomology-gaga/comparison-bijective.md)
- [Reading a differential in a local coordinate](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/read-differential-smul-d-coord.md)

## Expansion

Compare the two Wronskian determinants in a common local parameter, including the effect
of replacing the transported basis by an orthonormal basis. Check the comparison with
the restriction of the Wronskian at each embedding in the cited references.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*,
  Algebra & Number Theory 8 (2014), 89–140, §§2.1 and 2.3, pp. 95 and 97–98, proof of
  Theorem 4.5.1, pp. 121–122, and §4.6, p. 123.
- R. de Jong, *Arakelov invariants of Riemann surfaces*,
  Documenta Mathematica 10 (2005), 311–329. In arXiv:math/0312357v2, see §2, p. 5, before
  Proposition 2.1, and §3, Lemma 3.1 and the proof of Proposition 3.2, pp. 10–11
  (restriction of the Wronskian isomorphism at each embedding), and Proposition 3.6, p. 13.
- R. Vakil, *The Rising Sea: Foundations of Algebraic Geometry*, Princeton University Press,
  author's version of 21 October 2025, Theorem 21.2.26(b) (differentials), Exercise 21.4.I
  (genus) and Theorem 24.1.9 (flat base change).
