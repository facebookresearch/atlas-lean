# DG frames compute the model mapping function complex

Let Γ be a native DG frame on a U-small C over R. For a V-small R-linear DG category D, the simplicial set M_n=Hom_DGCat(Γⁿ,D), with precomposition simplex maps, is Kan and represents the model homotopy function complex from C to D in the V-DG model. For the native target universe, it is the existing dgMapping construction; its specified postcomposition maps are retained.

## Proof sketch

Universe compatibility makes Γ a V-Reedy cofibrant resolution. It is a cosimplicial frame on Γ⁰, which is cofibrant and weakly equivalent to C. Every DG category D is fibrant. The frame tensor/Hom Quillen adjunction therefore makes Hom(Γ,D) Kan, and the comparison of left/right function complexes identifies it with the homotopy function complex. The comparison uses the frame maps and the augmentation.

## Depends on

- [DGFrame](../../../not-yet-classified/cosimplicial-dgmapping-models/dgframe.md)
- [Dg Mapping](../../../../AlgebraicGeometry/not-yet-classified/derived-dgmoduli/dg-mapping.md)

## Proof depends on

- [The unpointed DG-category model structure](tabuada-dg-category-model.md)
- [DG model cofibrations and resolutions persist under universe enlargement](dg-model-universe-compatibility.md)
- [An augmented Reedy resolution is a frame on its degree-zero term](../../../../Topology/homotopical-algebra/model-category-development/reedy-diagram-models/resolution-is-frame-on-degree-zero.md)

## Expansion

- Construct the frame tensor–Hom Quillen adjunction (Hovey, Corollary 5.4.4) and compare the left and right homotopy function complexes via the diagonal of the bisimplicial Hom (Proposition 5.4.7 and Theorem 5.4.9).

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Corollary5.4.4, Proposition5.4.7 and Theorem5.4.9, pp131–133, actual frame Hom Quillen adjunction and homotopy function-complex comparison.
- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae 167 (2007), 615–667, DOI 10.1007/s00222-006-0025-y — [source edition](https://arxiv.org/pdf/math/0408337v7), §4, cosimplicial mapping-space definition, p17, and §2 universe conventions, pp9–10.
