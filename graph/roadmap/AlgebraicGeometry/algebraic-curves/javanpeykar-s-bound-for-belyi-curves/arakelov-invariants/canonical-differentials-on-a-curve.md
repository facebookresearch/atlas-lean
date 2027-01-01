# Canonical differentials on a smooth projective curve

Let $C$ be a smooth projective geometrically connected curve over a field $k$ of characteristic
zero. Write $g=\dim_k H^1(C,\mathcal O_C)$ and $\omega_C=\Omega^1_{C/k}$ for the genus and
the line bundle of regular differentials. Then

$$
\dim_k H^0(C,\omega_C)=g,\qquad \deg(\omega_C)=2g-2.
$$

In terms of the divisor of any nonzero rational differential $\eta$ on $C$, the degree formula is

$$
\sum_{x\in C\ \mathrm{closed}} [\kappa(x):k]\operatorname{ord}_x(\eta)=2g-2,
$$

where $\kappa(x)$ is the residue field and the order is that of the coefficient of $\eta$
relative to a local generator of $\omega_C$.

## Depends on

- [Is Proper Curve](../../divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/is-proper-curve.md),
  for the curve hypothesis in the definitions of genus and degree
- [The sheaf of relative Kähler differentials](../../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/the-sheaf-of-relative-k-hler-differentials-over/kaehler.md),
  for $\omega_C$
- [Cohomology on a proper curve](../../divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/cohomology.md)
- [Genus as the dimension of first cohomology](../../divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/genus.md)
- [Degree of a line bundle](../../divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/degree.md)
- [Principal Scheme Cycle](../../../algebraic-stacks/chow-groups-of-stacks-and-intrinsic-normal-cones/stack-cycle-geometry/principal-scheme-cycle.md),
  for the order at $x$ of a rational function representing the local coefficient
- [Cycle Degree](../../../arakelov-geometry/adelic-metrics-and-heights/adelic-closed-cycle-heights/cycle-degree.md),
  for the residue-field weights of a zero-cycle

## Proof depends on

- [The sheaf of relative differentials of a smooth morphism to an affine scheme is locally free](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-vector-bundle-kaehler.md),
  for local freeness of rank one
- [Is Vector Bundle one iff](../../divisors-line-bundles-and-cohomology-of-curves/curve-vector-bundles/is-vector-bundle-one-iff.md),
  for the equivalence with invertibility
- [Smooth schemes over a field are reduced](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-reduced-of-smooth-over-field.md)
- [Reduced schemes over a perfect field are geometrically reduced](../../../schemes-and-morphisms/schemes-and-varieties-over-a-field/geometric-properties-of-schemes-over-a-field/of-is-reduced-of-perfect-field.md)
- [Connected Component eq irreducible Component of smooth](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/connected-component-eq-irreducible-compo-2.md),
  for irreducibility of the connected curve
- [Proper and universally closed morphisms](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-and-universally-closed-morphisms/of-geometrically-integral.md), for the constant global functions of a proper geometrically integral scheme
- [Dimension of the space of constant global functions](../../divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/finrank-cohomology-zero-structure-module.md)
- [Standard results of coherent cohomology on projective varieties](../../../birational-geometry/standard-results-of-coherent-cohomology.md),
  for finiteness and Serre duality for $\mathcal O_C$ (item 2) and the coefficient of $t$ in
  $\chi(C,\omega_C^{\otimes t})$ (item 3)
- [Regularity of the local rings of a smooth scheme over a field](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-regular-local-ring-stalk-of-smooth.md)
- [Noether normalization for nonzero finite-type commutative algebras over a field](../../../../RingTheory/integral-extensions/noether-normalization.md),
  for finiteness of the residue fields of closed points over $k$
- [Geometric degrees by divisors of sections](../../../intersection-theory/geometric-degrees-by-divisors-of-sections.md),
  for the intersection degree of a line bundle in terms of the divisor of a nonzero rational
  section (items 1–3, $d=m=1$)

## Related topics

For orders expressed in a uniformizer coordinate on a curve model, see:

- [Closed points and places](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-models-of-a-function-field/place-equiv.md)
- [The coordinate differential spans](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/dcoord-generates.md)
- [Order of a differential at a place](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/ord-differential.md)

## Sources

- R. Vakil, [*The Rising Sea: Foundations of Algebraic Geometry*](https://math.stanford.edu/~vakil/216blog/FOAGoct2125public.pdf),
  Princeton University Press, author's version of 21 October 2025, Exercise 18.4.C, Theorem 18.5.1
  and (18.5.1.1), §§18.5.2–3, Exercise 18.5.A, §21.3.1 and Remark 29.4.10.
