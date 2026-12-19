# Monoid algebras as graded direct sums

Let $R$ be a commutative semiring with identity, let $M,D$ be monoids written additively, and let $f:M\to D$ preserve addition and zero. Assume equality in $D$ is decidable. In the monoid algebra $R[M]$, write $A_i$ for the submodule of finite sums supported on exponents $m$ with $f(m)=i$. The summation map

$$\bigoplus_{i\in D} A_i\longrightarrow R[M],\qquad (x_i)_i\longmapsto\sum_i x_i$$

is bijective. In other words, each element has exactly one finitely supported family of homogeneous components with that sum. Finiteness concerns the family of nonzero components, not $M$, $D$, or the fibers of $f$.

## Idea

Collecting terms with the same degree writes each finite sum as a sum of homogeneous pieces. The degree-map law makes multiplication compatible with this decomposition.

Related reading: [Testing membership in a homogeneous ideal by degree](../../../RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md).

## Statements

- [The fiber components form an internal direct sum](internal-direct-sum.md)
- [The component supported on one degree fiber](component-from-a-degree-fiber.md) — defines each summand by its support.
- [The natural component is the image of a coefficient insertion](natural-component-at-one-exponent.md) — identifies an individual summand for the identity grading.
- [Multiplication adds degrees in monoid order](multiplication-respects-degree.md) — checks that the components form a grading of the algebra.
- [A single exponent contributes to just its labeled component](decomposing-one-term.md) — locates a basis term in its summand.
- [The natural homogeneous projection selects one term](extracting-a-natural-component.md) — recovers a single coefficient in the natural grading.
- [Direct-sum coordinates preserve convolution](multiplication-in-external-coordinates.md) — expresses multiplication after decomposition.
- [The coefficient-family equivalence as an algebra isomorphism](algebra-equivalence-in-coordinates.md) — assembles the coordinate formulas into an equivalence.

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), §1.1.1, pp. 11–12, including Example 1.1.2, and §1.1.2, opening display on p. 15, for the integral group-ring example and, for grading and regrouping in general, the abelian grading-group setting of the introduction (pp. 6, 8–9). The linked Mathlib results also allow noncommutative grading monoids.
