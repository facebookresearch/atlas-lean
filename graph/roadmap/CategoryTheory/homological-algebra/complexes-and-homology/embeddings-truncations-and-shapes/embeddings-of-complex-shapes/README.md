# Embeddings of complex shapes

An embedding between two complex shapes is an injective map of index types carrying every related pair of source indices to a related pair in the target. Reflection of the relation is not required.

## Idea

Preserving an allowed arrow lets a differential keep its direction when degrees are relabelled. An embedding can nevertheless acquire new neighbours in the larger shape.

## Statements

- [Embeddings of complex shapes — definition](statement.md) (`ComplexShape.Embedding`)

## In Mathlib

- [Two embeddings are complementary when their degree images partition the ambient index type (`ComplexShape.Embedding.AreComplementary`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Embedding/AreComplementary.lean#L38 "ComplexShape.Embedding.AreComplementary")
- [Detect a predecessor at a boundary that is missing from the embedded shape (`ComplexShape.Embedding.BoundaryGE`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Embedding/Boundary.lean#L48 "ComplexShape.Embedding.BoundaryGE")
- [Require zero terms at every degree outside the embedded shape (`HomologicalComplex.IsStrictlySupported`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Embedding/IsSupported.lean#L42 "HomologicalComplex.IsStrictlySupported")
