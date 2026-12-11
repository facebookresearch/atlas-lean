# Homogeneous products and degree-zero projection

Every homogeneous component gives an additive projection. A homogeneous factor lets one read a component of a product without summing over many degrees, provided one can cancel its degree on the correct side. Projection to degree zero has a different condition: for the canonically ordered commutative index monoids below, it preserves multiplication as well as addition.

## Components and homogeneous factors

- [Additive projection onto a homogeneous component](projecting-to-one-degree.md)
- [A homogeneous left factor selects a component of the right factor](a-homogeneous-left-factor.md)
- [A homogeneous right factor selects a component of the left factor](a-homogeneous-right-factor.md)

## Degree zero

- [Projection to the degree-zero piece as a semiring homomorphism](projecting-to-degree-zero.md)
- [The degree-zero projection retracts the inclusion](retracting-the-inclusion.md)

## Maps between graded semirings

- [Restricting a degree-preserving map to the zero pieces](restricting-a-graded-map.md)
- [Degree-preserving maps commute with extracting components](mapping-a-component.md)

## Related results

- [The irrelevant ideal of a graded semiring](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/irrelevant-ideal.md)
- [A submodule closed under all degree projections](https://github.com/facebookresearch/atlas-lean/blob/eb6df8d2bbb7bbbc22fea9192be0a94b6ecb003d/graph/roadmap/Algebra/graded-structures/homogeneous-submodules-and-subsemirings/projection-closed-submodule.md)
- [A semiring filtration compatible with the unit and multiplication](https://github.com/facebookresearch/atlas-lean/blob/3f040368773aeea96a163f1225745654db774e25/graph/roadmap/Algebra/graded-structures/filtered-rings-and-additive-groups/semiring-filtration.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, (20.1), p. 116, for ordinary commutative rings graded by nonnegative integers, multiplication of graded pieces, and the degree-zero subring. This is background for that special case, not a source for the one-sided cancellation or semiring generality.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [component projections and homogeneous products](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean), lines 98, 127, 132, 287 and 294; [maps on the zero piece and on components](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/RingHom.lean#L260-L303).
