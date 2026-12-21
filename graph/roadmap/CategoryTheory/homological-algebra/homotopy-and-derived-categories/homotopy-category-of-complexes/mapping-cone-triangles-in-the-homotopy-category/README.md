# Mapping-cone triangles in the homotopy category

Let C be preadditive and admit binary biproducts. In the homotopy category of integer-graded cochain complexes over C, the distinguished triangles are precisely those isomorphic to a triangle X → Y → Cone(f) → X[1] obtained from a cochain map f:X → Y by passing to the homotopy category.

## Idea

For the identity map, the cone is contractible. The resulting triangle therefore has zero third vertex up to isomorphism in the homotopy category, even though the cone complex can have nonzero terms.

## Statements

- [Distinguishedness by a mapping cone](distinguishedness-by-a-mapping-cone.md) — `HomotopyCategory.Pretriangulated.distinguishedTriangles`.

## In Mathlib

- [A triangle from a degreewise split short complex (`CochainComplex.trianglehOfDegreewiseSplit`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomotopyCategory/DegreewiseSplit.lean#L77 "CochainComplex.trianglehOfDegreewiseSplit")
