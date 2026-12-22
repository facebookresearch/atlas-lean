# Triangulated functors

Let C and D be pretriangulated categories and F:C → D a functor equipped with coherent commutation isomorphisms for the integer shifts. F is triangulated when each distinguished triangle of C becomes a distinguished triangle of D after applying F to its arrows and using the shift comparison on the last arrow.

## Idea

The last arrow of an image triangle initially ends at the image of a shift. The chosen comparison with the shift of the image supplies the correct target for a triangle.

## Statements

- [Preservation of distinguished triangles](preservation-of-distinguished-triangles.md) — `CategoryTheory.Functor.IsTriangulated`.

## In Mathlib

- [Triangulatedness for a right adjoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/Adjunction.lean#L55 "CategoryTheory.Adjunction.isTriangulated_rightAdjoint")
