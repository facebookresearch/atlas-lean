# The Cartesian-section localization

For a presentable fibration E→K over U-small K, Γ_Cart(E/K) is an accessible reflective localization of Γ(E/K), hence U-presentable.

## Proof sketch

For each edge, restriction from the full section category to its interval section category is accessible and preserves limits, so it is a right adjoint. Over the interval the Cartesian sections are reflective and equivalent to the presentable target fiber; their reflector is therefore accessible. Pull that localization back along the restriction right adjoint using the inverse-localization theorem. Intersect these edge localizations over the U-small set of edges. Its objects are exactly the Cartesian sections.

## Depends on

- [A presentable fibration](../accessibility-and-ind-categories/presentable-fibration.md)
- [Presentability of all sections](../accessibility-and-ind-categories/presheaves-and-ind-completions/accessible-category-constructions/presentable-section-category.md)

## Proof depends on

- [Reflection to Cartesian interval sections](../accessibility-and-ind-categories/cartesian-edge-section-reflection.md)
- [Inverse image of a localization along a right adjoint](right-adjoint-inverse-localization.md)
- [Intersections of accessible localizations](accessible-localization-intersections.md)
- [Left-adjoint existence for presentable infinity-categories](presentable-left-adjoint-criterion.md)
- [Adjoints between accessible infinity-categories are accessible](adjoints-between-accessible-categories-are-accessible.md)
- [Accessible reflective localizations preserve presentability](accessible-localization-is-presentable.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.5.3.17(2), Lemmas 5.5.3.15–16 and 5.5.4.17–18.
