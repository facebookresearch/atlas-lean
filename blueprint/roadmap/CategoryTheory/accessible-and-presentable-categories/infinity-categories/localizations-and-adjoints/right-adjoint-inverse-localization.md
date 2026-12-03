# Inverse image of a localization along a right adjoint

Let f:C→D preserve U-small colimits between U-presentable categories and let f* be its right adjoint. If C₀⊂C is an accessible reflective localization, then {d∈D:f*d∈C₀} is an accessible reflective localization of D.

## Proof sketch

Choose U-small S with C₀ the S-local objects. By adjunction, the stated inverse image is exactly the f(S)-local objects of D. The small-map localization theorem supplies its presentable accessible reflector. The pullback is along f*, not an arbitrary colimit-preserving functor.

## Depends on

- [Accessible reflective localization](accessible-reflective-localization.md)
- [Presentable infinity-category](../accessibility-and-ind-categories/presentable-infinity-category.md)

## Proof depends on

- [Small generators for an accessible localization](accessible-localization-small-generators.md)
- [Localization at a small class of maps is presentable](localization-at-small-class-of-maps.md)
- [Right-adjoint existence for presentable infinity-categories](presentable-right-adjoint-criterion.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemma 5.5.4.17 and full f(S)-orthogonality proof.
