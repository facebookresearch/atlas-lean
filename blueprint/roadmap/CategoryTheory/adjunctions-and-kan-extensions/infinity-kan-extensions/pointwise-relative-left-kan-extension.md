# Relative left Kan extensions are computed by transported fibre colimits

Let i:A0⊆A be a full inclusion of U-small infinity-categories, p:E→B a coCartesian fibration of infinity-categories in an enclosing universe, b:A→B and F0:A0→E over b|A0. For each a, transport F0(c) along b(c→a) to form T_a:A0/a→E_(b(a)). Suppose every T_a has a colimit L_a, and every transport out of E_(b(a)) preserves this colimit. Then F0 admits a p-left Kan extension F:A→E over b, with F(a) equivalent to L_a.

## Proof sketch

CoCartesian lifts move each local diagram to the single fibre over b(a). Its fibre colimit remains a colimit after every further transport, so the source relative-colimit criterion makes its cocone a p-colimit. The relative left-Kan existence criterion assembles these p-colimits into a lift of b extending F0. Only these local fibre colimits are required; no colimit completeness of the total E is assumed.

## Depends on

- [Relative left Kan extension along a full subcategory](relative-left-kan-extension.md)
- [Relative colimit for an inner fibration](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/relative-infinity-colimit.md)
- [Cocartesian Fibration](../../../Topology/not-yet-classified/categorical-cocartesian-sections/cocartesian-fibration.md)
- [Colimit in an infinity-category](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 4.3.1.10, Corollary 4.3.1.11 and Lemma 4.3.2.13, complete transported-fibre/existence proofs.
