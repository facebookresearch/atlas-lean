# Fiberwise colimits on Grothendieck constructions

Let F be a functor from C to categories and let G map its Grothendieck construction to H. For every base arrow f from X to Y, assume the diagram obtained by transporting the fiber over X to the fiber over Y and then applying G has a colimit. There is a functor from C to H taking X to the colimit of G on the fiber over X; on f it takes the map induced by transport and the colimit injections.

## Idea

Think of the construction in two layers. First forget distinctions that the arrows inside one fiber identify. A base arrow respects those identifications, so the map it induces does not depend on the representative in the source fiber.

## Statements

- [The functor of fiberwise colimits](the-functor-of-fiberwise-colimits.md) — `CategoryTheory.Limits.fiberwiseColimit`.

## In Mathlib

- [A comparison between fiberwise colimits and limits — `CategoryTheory.Limits.fiberwiseColimitLimitIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Grothendieck.lean#L42 "CategoryTheory.Limits.fiberwiseColimitLimitIso")
