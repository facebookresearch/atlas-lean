# Right adjoints from universal arrows

A functor G:D → C has a left adjoint exactly when, for every A in C, the category of arrows A → G(B) has an initial object. Morphisms in that category are arrows B → B′ in D making the triangle from A commute.

## Idea

The universal arrow chooses the object L(A). For a map A → A′, initiality gives the unique compatible map L(A) → L(A′), so the choices assemble into a functor.

## Statements

- [Right adjoints from universal arrows](statement.md) — `CategoryTheory.isRightAdjoint_iff_hasInitial_structuredArrow`.
