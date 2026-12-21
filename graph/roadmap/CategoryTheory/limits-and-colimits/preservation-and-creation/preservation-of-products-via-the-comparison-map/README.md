# Preservation of products via the comparison map

Let $G:C\to D$ be a functor and $(X_j)_{j\in J}$ a family of objects of $C$ indexed by a type $J$, regarded as a discrete category (only identity arrows). Suppose the products of the $X_j$ and of the $G(X_j)$ exist and $G$ preserves the limit of this diagram. Then there is a canonical isomorphism $G(\prod_j X_j)\cong\prod_j G(X_j)$.

## Idea

For a binary product the comparison sends a point to its two coordinates in sets. Its inverse is obtained by using the two projections from the chosen target product as the legs of a cone.

## Statements

- [Comparison for a preserved product](comparison-for-a-preserved-product.md) — `CategoryTheory.Limits.PreservesProduct.iso`.

## In Mathlib

- [The binary product comparison — `CategoryTheory.Limits.PreservesLimitPair.iso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Shapes/BinaryProducts.lean#L95 "CategoryTheory.Limits.PreservesLimitPair.iso")
