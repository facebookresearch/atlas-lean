# Pointwise left Kan extensions

For L:C → D, F:C → H and Y in D, a pointwise left Kan extension at Y exists when the following diagram admits a colimit in H: index it by pairs (c,u:L(c) → Y) and their commuting triangles, and send (c,u) to F(c).

## Idea

At one target object, the indexing category records every arrow from the image of L to that object. Taking the colimit glues the contributions from those arrows and their factorisations.

## Statements

- [Pointwise left Kan extensions](statement.md) — `CategoryTheory.Functor.HasPointwiseLeftKanExtensionAt`.
