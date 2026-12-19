# Homological functors

Let C be pretriangulated, with its zero object, preadditive structure and additive integer shifts, and let A be abelian. A functor F:C → A is homological if it preserves zero morphisms and for every distinguished triangle X → Y → Z → X[1], the sequence F(X) → F(Y) → F(Z) is exact at F(Y).

## Idea

The condition turns the first two arrows of a distinguished triangle into an exact pair. Applying the same test to rotations gives the other positions in the associated sequence.

## Statements

- [Exactness after applying a homological functor](exactness-after-applying-a-homological-functor.md) — `CategoryTheory.Functor.IsHomological`.

## In Mathlib

- [The additive Yoneda functor on distinguished triangles](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/Yoneda.lean#L56 "CategoryTheory.Pretriangulated.preadditiveYoneda_map_distinguished")
