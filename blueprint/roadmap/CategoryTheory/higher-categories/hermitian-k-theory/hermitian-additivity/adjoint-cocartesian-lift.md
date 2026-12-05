# Cocartesian lifts from a fully faithful adjoint

Let $p\colon\mathcal D\to\mathcal E$ have a fully faithful left adjoint $g$, and assume that $\mathcal D$ has pushouts and $p$ preserves them. Then $p$ is a cocartesian fibration. A map $p(X)\to Y$ has a cocartesian lift $X\to X\sqcup_{gp(X)}g(Y)$. An arrow $X\to X'$ is cocartesian exactly when its counit square with $gp(X)\to gp(X')$ is a pushout. Dually a fully faithful right adjoint and preservation of pullbacks give cartesian lifts. In particular a split Verdier projection of stable categories is bicartesian.

## Proof sketch

Apply the adjunction to the mapping-space criterion for a cocartesian arrow. That criterion becomes the pushout universal property of the counit square. Full faithfulness identifies p(g (Y)) with Y, and preservation of the displayed pushout makes the constructed arrow a lift. Apply the same argument to opposites.

## Depends on

- [Adjunction of infinity-categories](../../infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Cartesian fibration of quasi-categories](../../infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/cartesian-fibration.md)
- [Cocartesian Fibration](../../../../Topology/not-yet-classified/categorical-cocartesian-sections/cocartesian-fibration.md)
- [The split Poincaré–Verdier criterion](../poincare-verdier-sequences/split-poincare-verdier-criterion.md)

## Expansion

1. Apply the mapping-space universal property to the pushout along the counit and use full faithfulness of the adjoint to identify its image under p. Apply the opposite-category argument for cartesian lifts.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Lemma 2.6.1 and Corollary 2.6.2 with proof, pp. 60–61.
