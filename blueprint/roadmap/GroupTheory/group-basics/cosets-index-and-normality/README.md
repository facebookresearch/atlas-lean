# Cosets, index and normality

The index of a subgroup, subgroups of index two, products with a normal subgroup, and the normal core of a subgroup. Lagrange's theorem is [Lagrange's theorem](../lagrange-theorem.md); the other standard facts are Mathlib declarations, linked below.

- [Index of a subgroup](subgroup-index.md)
- [A subgroup of index two is normal](index-two-subgroup-is-normal.md)
- [The product of a subgroup and a normal subgroup](product-with-normal-subgroup.md)
- [Normal core of a subgroup](normal-core.md)

## In Mathlib

- [Tower law for the index of subgroups](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Index.lean#L105 "Subgroup.relIndex_mul_index")
- [Left and right cosets of a subgroup correspond under inversion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coset/Defs.lean#L130 "QuotientGroup.quotientRightRelEquivQuotientLeftRel")
- [A subgroup is normal if and only if its left and right cosets coincide](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coset/Basic.lean#L191 "normal_iff_eq_cosets")
- [Normal closure of a subset of a group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Basic.lean#L634 "Subgroup.normalClosure")
