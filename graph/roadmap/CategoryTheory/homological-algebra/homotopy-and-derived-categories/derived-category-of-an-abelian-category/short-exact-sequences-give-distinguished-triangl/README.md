# Short exact sequences give distinguished triangles

Let C be abelian with a chosen derived category and localization functor Q. For a short exact sequence of integer-graded cochain complexes X → Y → Z, the triangle Q(X) → Q(Y) → Q(Z) → Q(X)[1] with the induced first two arrows and the canonical connecting morphism is distinguished. Here [1] denotes the shift by one in the derived category.

## Idea

The connecting map supplies the third side of the triangle. Unlike a degreewise splitting, the statement needs no choices of splittings of the short exact sequence.

## Statements

- [The distinguished triangle of a short exact sequence](the-distinguished-triangle-of-a-short-exact-sequ.md) — `DerivedCategory.triangleOfSES_distinguished`.

## In Mathlib

- [The triangle obtained from a short exact sequence in a single degree (`CategoryTheory.ShortComplex.ShortExact.singleTriangle_distinguished`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/SingleTriangle.lean#L77 "CategoryTheory.ShortComplex.ShortExact.singleTriangle_distinguished")
