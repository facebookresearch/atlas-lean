# Cofibers form a functor on arrows

Let C be a pointed infinity-category with finite colimits. The cofiber construction f:A→B↦B⊔_A0 defines a functor cofib:Fun(Δ^1,C)→C. It is left adjoint to X↦(0→X), and the comparison maps induced by commutative squares carry their full naturality and composition coherence.

## Proof sketch

Mapping the pushout cofib(f) into X gives the pullback of Map(B,X) and Map(A,0) over Map(A,X). This is exactly the mapping space in the arrow category from f to 0→X. The natural mapping-space equivalences assemble the adjunction and give the cofiber functor, including coherent functoriality.

## Depends on

- [Colimit in an infinity-category](../../infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [Is Zero Object](../../../../Topology/not-yet-classified/stable-infinity-mapping-spaces/is-zero-object.md)

## Proof depends on

- [Representability criterion for higher adjoints](../../infinity-category-theory/yoneda-and-presheaves/representability-criterion-for-adjoints.md)

## Sources

- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge University Press (2022) — [source edition](https://emilyriehl.github.io/files/elements.pdf), Definition4.4.5, printedp122, functorial cofiber universal lifting; §4.4.9–4.4.11, generalized-element functors and adjunctions. The displayed arrow adjunction is the mapping-space universal property.
