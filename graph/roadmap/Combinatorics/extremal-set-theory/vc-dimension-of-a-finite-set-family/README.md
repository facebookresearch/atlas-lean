# VC dimension of a finite set family

For a finite family of finite sets over a type with decidable equality, its VC dimension is the supremum of the cardinalities of its shattered sets, with value zero for an empty supremum. A set is shattered if all its subsets occur as intersections with members of the family.

## Idea

Two points are shattered only if all four patterns occur: neither point, the first alone, the second alone and both. It is the number of selectable patterns, not the largest member's size, that matters.

## Statements

- [The largest number of shattered points](the-largest-number-of-shattered-points.md) (`Finset.vcDim`)
