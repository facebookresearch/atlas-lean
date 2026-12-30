# Positivity on circles just inside the unit circle

Let $P$ be a self-inversive complex polynomial of degree $n\ge 1$. There is a real number
$r_0$ with $0<r_0<1$ such that for every $r_0<r<1$ and every $z\in\mathbb C$ with $|z|=r$,

$$
P(z)\ne 0\qquad\text{and}\qquad
\operatorname{Re}\!\left(\frac{nP(z)-zP'(z)}{P(z)}\right)>0.
$$

The same $r_0$ works for all angles. Roots on the unit circle, including multiple roots,
are allowed.

## Depends on

- [Self-inversive polynomials](self-inversive.md)
- [Coefficients of the formal derivative](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/coefficients-of-the-formal-derivative/statement.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

- [The logarithmic derivative of a split polynomial](logarithmic-derivative-over-roots.md), applied over $\mathbb C$.
- [The fundamental theorem of algebra](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), for splitting over $\mathbb C$.
- [Conjugate reversal preserves individual root multiplicities](reflection-and-root-multiplicity.md)
- [Root multiplicities sum to the degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)
- [The contribution of a unit-circle root inside the disk](unit-root-real-part.md)
- [The contribution of a reflected pair on the unit circle](reflected-pair-real-part.md)
- [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md), for compactness of the circle.
- [A thickening of a compact set stays inside an open set containing it](../../../../Topology/metric-spaces/compact-set-thickening-in-an-open-set.md), applied to the contributions from the off-circle pairs only.

## Sources

[Conventions for the reflected derivative](README.md#conventions-for-the-reflected-derivative). The positivity statement is derived here.
