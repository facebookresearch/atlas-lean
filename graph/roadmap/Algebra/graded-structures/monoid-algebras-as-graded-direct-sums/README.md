# Monoid algebras as graded direct sums

The natural degree of a monoid-algebra term is its exponent. A degree map can group several exponents into the same component. Grouping coefficients is an additive construction; preserving the unit and sums of exponents is what lets the resulting degrees track products. The external direct sum below gives another description in which multiplication is convolution, not pointwise multiplication.

## Which terms belong to a component?

- [The component supported on one degree fiber](component-from-a-degree-fiber.md)
- [The natural component is the image of a coefficient insertion](natural-component-at-one-exponent.md)
- [Multiplication adds degrees in monoid order](multiplication-respects-degree.md)

## The homogeneous decomposition

- [The fiber components form an internal direct sum](internal-direct-sum.md)
- [A single exponent contributes to just its labeled component](decomposing-one-term.md)
- [The natural homogeneous projection selects one term](extracting-a-natural-component.md)

## External coefficient coordinates

- [Direct-sum coordinates preserve convolution](multiplication-in-external-coordinates.md)
- [The coefficient-family equivalence as an algebra isomorphism](algebra-equivalence-in-coordinates.md)

## Related graded constructions

- [Testing membership in a homogeneous ideal by degree](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md)
- [Degree-one generators of the Rees algebra](https://github.com/facebookresearch/atlas-lean/blob/9e885141780c33ec7d8293980028f6a70223e872/graph/roadmap/RingTheory/ideals-and-constructions/affine-dilatations/rees-degree-one-generators.md)

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), §1.1.1, pp. 11–12, including Example 1.1.2, and §1.1.2, opening display on p. 15, for the integral group-ring example and, for grading and regrouping in general, the abelian grading-group setting of the introduction (pp. 6, 8–9). The linked Mathlib results also allow noncommutative grading monoids.
