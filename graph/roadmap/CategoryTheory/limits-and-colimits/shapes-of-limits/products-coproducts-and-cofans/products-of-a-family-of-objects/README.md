# Products of a family of objects

For a family of objects indexed by a type S in a category C, a product exists if the diagram from the discrete category on S has a limit: an object with a projection to each factor such that every family of maps from a common source factors uniquely through those projections.

## Idea

A map to the product remembers its component to each factor, with no compatibility conditions between distinct factors. For the empty family this asks for exactly one map from each object.

## Statements

- [Existence of an indexed product](existence-of-an-indexed-product.md) — `CategoryTheory.Limits.HasProduct`.
- [Projections of a map between reindexed products](projections-of-a-map-between-reindexed-products.md) (`CategoryTheory.Limits.Pi.map'_comp_π`)

## In Mathlib

- [Combining product cones](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/CombinedProducts.lean#L49 "CategoryTheory.Limits.Fan.combPairIsLimit")
- [Existence of all finite products](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/FiniteProducts.lean#L37 "CategoryTheory.Limits.HasFiniteProducts")
- [Products in the opposite category](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Opposites/Products.lean#L60 "CategoryTheory.Limits.hasProducts_opposite")
- [Obtaining binary products from indexed products](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/PiProd.lean#L57 "CategoryTheory.Limits.hasBinaryProduct_of_products")
