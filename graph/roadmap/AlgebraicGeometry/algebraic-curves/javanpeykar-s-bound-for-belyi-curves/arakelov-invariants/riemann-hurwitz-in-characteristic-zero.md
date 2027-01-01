# Riemann–Hurwitz for curves in characteristic zero

Let $k$ be an algebraically closed field of characteristic zero and $f\colon X\to Y$ a finite
nonconstant morphism of smooth projective connected curves over $k$. Let $g_X,g_Y$ be their
genera and $d$ the degree of $f$. For each $x\in X(k)$ let $e_x$ be the order at $x$ of the
pullback of a uniformizer at $f(x)$.

The map $f^*\Omega^1_{Y/k}\to\Omega^1_{X/k}$ on differentials has zero divisor
$R=\sum_{x\in X(k)}(e_x-1)[x]$, supported on the ramification points. The genera satisfy

$$
2g_X-2=d(2g_Y-2)+\sum_{x\in X(k)}(e_x-1).
$$

For $Y=\mathbb P^1_k$ the genus $g_Y$ is zero and the term $d(2g_Y-2)$ is $-2d$.

## Depends on

- [Genus of a smooth proper curve](../../jacobians-and-compactified-jacobians/jacobians-of-curves/genus.md)
- [A finite morphism of curves has constant degree](../belyi-s-theorem-proof/finite-morphism-of-curves-constant-degree.md), for the degree of $f$
- [Points and places over an algebraically closed field](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-models-of-a-function-field/point-equiv-place.md), for the order at a point
- [Divisors on a curve](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Order at a place](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)
- [Uniformizer at a place](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/uniformizer.md)
- [Coordinate differential](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/d-coord.md)
- [Order of a differential at a place](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/ord-differential.md)
- [The sheaf of relative Kähler differentials](../../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/the-sheaf-of-relative-k-hler-differentials-over/kaehler.md)
- [Pullback map on differentials](../../../schemes-and-morphisms/sheaves-of-modules-on-schemes/differential-forms-on-schemes/local-differential-pullbacks/pullback-differential.md)
- [The unramified locus of a commutative algebra](../../../../RingTheory/algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/the-unramified-locus-of-a-commutative-algebra/the-unramified-locus-of-a-commutative-algebra.md), for the ramification points
- [Projective space over a field](../../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md), for $\mathbb P^1_k$

## Proof depends on

- [Fibres of a finite morphism of curves and extensions of places](fibres-and-extensions-of-places.md)
- [The fundamental identity for places over a valuation ring](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/sum-ramification-index-mul-inertia-deg-f.md)
- [Pullback of divisors weighted by ramification indices](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/pullback-over.md)
- [Canonical differentials on a smooth projective curve](canonical-differentials-on-a-curve.md)
- [Rationality of places over an algebraically closed field](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/is-rational-of-is-curve-over.md)
- [Rationality and residue degree one](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/evaluation-at-rational-places/is-rational-iff-deg-eq-one.md)
- [Module of Kähler differentials](../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md), for the rules of differentiation
- [Sections of the sheaf of differentials over an affine open](../../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/the-sheaf-of-relative-k-hler-differentials-under/kaehler-affine-open-equiv.md)
- [The sheaf of differentials of a smooth morphism is locally free](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-vector-bundle-kaehler.md)
- [The cotangent space as the fibre of the differentials](../../../../RingTheory/algebras-and-differentials/conormal-modules-and-cotangent-complexes/conormal-module-of-an-ideal/cotangent-space-equiv-tensor-kaehler.md)
- [Nakayama's lemma for maps onto a finite module](../../../../RingTheory/local-rings/nakayama-surjectivity-criterion.md)
- [Exactness at the middle of the tower sequence for differentials](../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/k-hler-differentials/tower-sequence-exact-at-the-middle.md)
- [Passing to a larger base in a tower surjects on differentials](../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/k-hler-differentials/tower-sequence-surjectivity.md)
- [The places of degree one of $K(x)$](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/rat-func-rational-places/eq-place-of-point-or-eq-place-infty-of-d.md), for the genus of $\mathbb P^1_k$
- [Order of a rational function at infinity](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/ord-place-infty.md), for the genus of $\mathbb P^1_k$

## Sources

- R. Vakil, [*The Rising Sea: Foundations of Algebraic Geometry*](https://math.stanford.edu/~vakil/216blog/FOAGoct2125public.pdf),
  Princeton University Press, author's version of 21 October 2025, Exercise 18.4.G,
  Proposition 21.4.2, the local computation on pp. 618–619, Theorem 21.4.3 (21.4.3.1)
  and Exercise 21.4.J; see also Examples 18.5.4 and 21.4.6 for the projective line.
