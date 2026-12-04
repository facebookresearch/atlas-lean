# H0 equivalences give homotopy equivalences of DG Hom complexes

If a closed degree-zero f:x→y is invertible in H0(C), then postcomposition and precomposition with f induce chain homotopy equivalences of the appropriate Hom complexes. This holds for any DG category over a commutative ring.

## Proof sketch

Choose a closed inverse g and degree−1 homotopies r_x,r_y with dr_x=gf−1 and dr_y=fg−1. Composition with g is the inverse chain map. Postcomposition with the r terms gives the chain homotopies; precomposition uses the factor (−1)^n on degree n elements, as dictated by the DG Leibniz rule.

## Depends on

- [DGCat](../../../not-yet-classified/dgmodel-contracts/dgcat.md)

## Sources

- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190 — [source edition](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), §2.2, H0 and DG composition/homotopy formulas; §3.1 enriched Yoneda.
- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae 167 (2007), 615–667, DOI 10.1007/s00222-006-0025-y — [source edition](https://arxiv.org/pdf/math/0408337v7), §2, Definition2.1 and the Hom/H0 convention, pp8–9.
