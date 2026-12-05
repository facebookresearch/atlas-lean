# Cocartesian lifts from a fully faithful adjoint

Let $p:D→E$ have a fully faithful left adjoint g, with D admitting pushouts that p preserves. Then p is a cocartesian fibration: a map $p(X)→Y$ lifts to $X→X⊔_{gp(X)}g(Y)$. An arrow $α:X→X′$ is p-cocartesian exactly when the counit square gp(X)→gp(X′), $X→X′$ is cocartesian. Dually a fully faithful right adjoint and preserved pullbacks give cartesian lifts. A split Verdier projection of stable categories is consequently bicartesian.

## Proof sketch

Apply the adjunction to the mapping-space criterion for a cocartesian arrow. That criterion becomes the pushout universal property of the counit square. Full faithfulness identifies p(g(Y)) with Y, and preservation of the displayed pushout makes the constructed arrow a lift. Apply the same argument to opposites.

## Depends on

- [Adjunction of infinity-categories](../../infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Cartesian fibration of quasi-categories](../../infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/cartesian-fibration.md)
- [Cocartesian Fibration](../../../../Topology/not-yet-classified/categorical-cocartesian-sections/cocartesian-fibration.md)
- [The split Poincaré–Verdier criterion](../poincare-verdier-sequences/split-poincare-verdier-criterion.md)

## Expansion

1. Construct the actual coherent infinity-category, mapping-spectrum, finite-diagram and realization constructions used by this source result; retain every inherited model and exactness prerequisite.
2. Expand the cited proof route at its full stated domain. Include the Poincaré/enriched/spectral comparison.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Lemma2.6.1 and Corollary2.6.2 with proof, pp.60–61.
