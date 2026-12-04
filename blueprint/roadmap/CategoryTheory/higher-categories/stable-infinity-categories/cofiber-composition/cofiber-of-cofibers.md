# Cofiber of successive quotient maps

For composable maps A→B→C in a pointed infinity-category with finite colimits, there is a natural equivalence cofib(cofib(A→B)→cofib(A→C))≃cofib(B→C). The map between the first two cofibers is the one induced by the composable-map triangle.

## Proof sketch

Expand the left side as (C⊔_A0)⊔_(B⊔_A0)0. Pasting the pushouts and associating this finite colimit identifies it with C⊔_B0. Its universal cocones give a natural equivalence in the full category of composable-map diagrams, rather than separate objectwise choices.

## Depends on

- [Cofibers form a functor on arrows](cofiber-functor.md)

## Proof depends on

- [Colimit in an infinity-category](../../infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Sources

- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge University Press (2022) — [source edition](https://emilyriehl.github.io/files/elements.pdf), Definition4.4.5 and the opposite of Proposition4.3.11/Remark4.3.12, pp115–116 and122, composition/cancellation for families of pushout squares; direct finite-colimit expansion in the proof.
