# Homogeneous products and degree-zero projection

Every homogeneous component gives an additive projection. A homogeneous factor lets one read a component of a product without summing over many degrees, provided one can cancel its degree on the correct side. Projection to degree zero has a different condition: for the canonically ordered commutative index monoids below, it preserves multiplication as well as addition.

## Components and homogeneous factors

- [Additive projection onto a homogeneous component](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean#L98 "GradedRing.proj")
- [A homogeneous left factor selects a component of the right factor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean#L127 "DirectSum.coe_decompose_mul_add_of_left_mem")
- [A homogeneous right factor selects a component of the left factor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean#L132 "DirectSum.coe_decompose_mul_add_of_right_mem")

## Degree zero

- [The identity of a graded ring lies in the identity component](the-identity-lies-in-the-identity-component.md)
- [Units and nilpotent elements in the identity component of a graded ring](units-in-the-identity-component.md)
- [Projection to the degree-zero piece as a semiring homomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean#L287 "GradedRing.projZeroRingHom'")
- [The degree-zero projection retracts the inclusion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean#L294 "GradedRing.projZeroRingHom'_apply_coe")

## Maps between graded semirings

- [Restricting a degree-preserving map to the zero pieces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/RingHom.lean#L269 "GradedRingHom.gradedZeroRingHom")
- [Degree-preserving maps commute with extracting components](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/RingHom.lean#L301 "GradedRingHom.map_directSumDecompose")

## Related results

- [The irrelevant ideal of a graded semiring](../../../RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/irrelevant-ideal.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, (20.1), p. 116, for ordinary commutative rings graded by nonnegative integers, multiplication of graded pieces, and the degree-zero subring. This is background for that special case, not a source for the one-sided cancellation or semiring generality.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [component projections and homogeneous products](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean), lines 98, 127, 132, 287 and 294; [maps on the zero piece and on components](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/RingHom.lean#L260-L303).
