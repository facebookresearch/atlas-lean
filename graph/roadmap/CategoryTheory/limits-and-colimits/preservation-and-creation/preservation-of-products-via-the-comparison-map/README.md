# Preservation of products via the comparison map

Let G:C → D be a functor and let a family of objects of C be indexed by J. If its product exists, the product of its images exists, and G preserves the limit of this discrete diagram, then G applied to the product is canonically isomorphic to the product of the images.

## Idea

For a binary product the comparison sends a point to its two coordinates in sets. Its inverse is obtained by using the two projections from the chosen target product as the legs of a cone.

## Statements

- [Comparison for a preserved product](comparison-for-a-preserved-product.md) — `CategoryTheory.Limits.PreservesProduct.iso`.

## In Mathlib

- [The binary product comparison — `CategoryTheory.Limits.PreservesLimitPair.iso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Shapes/BinaryProducts.lean#L95 "CategoryTheory.Limits.PreservesLimitPair.iso")
