# Colimits detected on compact restrictions

For a κ-accessible U-presentable C and U-presentable D, f:C→D preserves U-small colimits if and only if it preserves U-small κ-filtered colimits and $f|_{C^κ}$ preserves κ-small colimits.

## Proof sketch

Identify C with Ind_κ(C^κ) using the compact-generator comparison; C^κ is essentially U-small and closed under κ-small colimits. Extend the restriction to a colimit-preserving F:P_U(C^κ)→D. Its κ-small colimit property makes F invert the generators of the presheaf reflector to Ind_κ(C^κ). Thus F factors through that reflector, and its factor preserves colimits because colimits in the reflective category are obtained by reflection. The factor and f agree by the filtered Ind universal property. The reverse direction is immediate.

## Depends on

- [Presentable infinity-category](../../presentable-infinity-category.md)
- [Kappa-compact object in an infinity-category](../../kappa-compact-object.md)

## Proof depends on

- [Ind from compact generators](../ind-compact-generation-equivalence.md)
- [Small colimits of compact objects](../../compact-objects-small-colimits.md)
- [Ind as a presheaf localization](../../../localizations-and-adjoints/ind-as-small-colimit-localization.md)
- [The filtered Ind universal property](../ind-filtered-colimit-universal-property.md)
- [Presheaves are the free small-colimit completion](../../../../../adjunctions-and-kan-extensions/infinity-kan-extensions/presheaves-free-cocompletion.md)
- [Accessible reflective localization](../../../localizations-and-adjoints/accessible-reflective-localization.md)
- [Accessible reflective localizations preserve presentability](../../../localizations-and-adjoints/accessible-localization-is-presentable.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.5.1.9; derived using the published presheaf/localization route rather than assuming arbitrary Ind/diagram commutation.
