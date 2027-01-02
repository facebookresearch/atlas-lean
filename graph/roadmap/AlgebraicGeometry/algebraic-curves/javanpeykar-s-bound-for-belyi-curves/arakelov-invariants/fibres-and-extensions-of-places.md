# Fibres of a finite morphism of curves and extensions of places

Let $f\colon X\to Y$ be a finite nonconstant morphism of smooth projective connected curves
over an algebraically closed field $k$ of characteristic zero. Write $d$ for the rank of
$f_*\mathcal O_X$ over $\mathcal O_Y$. Via $f^*$, the function field $k(X)$ is a finite separable
extension of $k(Y)$ of degree $d$.

For $y\in Y(k)$, let $v_y$ be the place of $k(Y)$ with valuation ring $\mathcal O_{Y,y}$.
The correspondence $x\mapsto w_x$ given by $\mathcal O_{w_x}=\mathcal O_{X,x}$ identifies the
set of points in $f^{-1}(y)$ with the places of $k(X)$ restricting to $v_y$. Restriction here
means taking the inverse image of the valuation ring under $f^*$.

For each such $x$, the residue degree $[\kappa(w_x):\kappa(v_y)]$ is one, and for any
uniformizer $t$ at $y$ the local ramification index satisfies

$$
e_x(f)=e(w_x/v_y)=\operatorname{ord}_{w_x}(f^*t).
$$

## Depends on

- [Curve model of a function field](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-models-of-a-function-field/curve-model.md)
- [Places of a function field](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/place.md)
- [Order at a place](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ord.md)
- [Uniformizer at a place](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/uniformizer.md)
- [Pulling back a valuation subring along a field homomorphism](../../../../RingTheory/valuation-rings/valuation-subrings-of-field-extensions/restrict-a-valuation-subring.md): the restriction of a place

## Proof depends on

- [A finite morphism of curves has constant degree](../belyi-s-theorem-proof/finite-morphism-of-curves-constant-degree.md)
- [Curve function fields over a perfect field](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-function-fields-from-a-transcendental-elem/is-curve-over-of-transcendental-of-perfe.md)
- [Points and places over an algebraically closed field](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/curve-models-of-a-function-field/point-equiv-place.md)
- [Places with the same valuation ring are equal](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/ext.md)
- [Membership in a valuation ring by order](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/place/mem-iff-ord-nonneg.md)
- [Rationality of places over an algebraically closed field](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/is-rational-of-is-curve-over.md)
- [Rationality and residue degree one](../../divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/evaluation-at-rational-places/is-rational-iff-deg-eq-one.md)
- [Stalks of smooth schemes over a regular ring are regular](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-regular-local-ring-stalk-of-smooth.md)
- [Dimension of a scheme smooth of relative dimension $n$](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/topological-krull-dim-le.md)
- [Equivalent conditions for a Noetherian local domain to be a DVR](../../../../RingTheory/valuation-rings/discrete-valuation-rings/dimension-one-characterizations.md): the local rings at the closed points
- [Separability of algebraic extensions of a perfect field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/algebraic-extensions-of-perfect-fields.md)

## Sources

- R. Vakil, [*The Rising Sea: Foundations of Algebraic Geometry*](https://math.stanford.edu/~vakil/216blog/FOAGoct2125public.pdf),
  Princeton University Press, author's version of 21 October 2025, Exercise 13.7.B, Theorem 16.3.3,
  Proposition 16.3.5, Definition 16.3.6, Exercises 16.3.C–D and §21.4, pp. 617–619.
- A. V. Sutherland, [*Introduction to Arithmetic Geometry*](https://math.mit.edu/classes/18.782/2013fa/LectureNotes19.pdf),
  MIT 18.782, Lecture 19, 12 November 2013, Theorem 19.2, Definition 19.3, §19.2, p. 3
  (points and places), Definitions 19.18, 19.19 and 19.21, and Theorem 19.22 (local indices,
  fibres and residue fields).
