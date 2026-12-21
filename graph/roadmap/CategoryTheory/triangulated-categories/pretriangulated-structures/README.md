# Pretriangulated structures

On a preadditive category with a zero object and additive integer shifts, a pretriangulated structure chooses distinguished triangles. They are closed under triangle isomorphisms, include the triangles whose first arrow is the identity X → X, third object is zero, and final target X[1] is the shift of X by one, and include a triangle beginning with each morphism. A triangle is distinguished exactly when its rotation is. For two distinguished triangles, every commutative square on their first arrows extends to a morphism of triangles.

## Idea

For a cochain map, the familiar model is its mapping-cone triangle. Distinguished triangles allow the same reasoning when only an isomorphic model of the cone is available.

## Statements

- [The pretriangulated axioms](the-pretriangulated-axioms.md) — `CategoryTheory.Pretriangulated`.

## In Mathlib

- [Distinguished triangles in the opposite category](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/Opposite/Pretriangulated.lean#L57 "CategoryTheory.Pretriangulated.Opposite.distinguishedTriangles")
- [The weak kernel associated to a distinguished triangle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/WeakKernels.lean#L38 "CategoryTheory.Pretriangulated.isWeakLimitKernelForkOfDistTriangle")
