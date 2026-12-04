# DG model cofibrations and resolutions persist under universe enlargement

For U⊂V and an R in U, the inclusion of U-small DG categories into V-small DG categories preserves quasi-equivalences, U-small colimits and cofibrations. In particular an augmented Reedy cofibrant resolution of a U-small C remains such a resolution in the V-model, using the same coefficient ring.

## Proof sketch

The free-category colimit construction uses the same small object and Hom data in both universes. The generating I,J maps are the same finite DG categories. A U-cofibration is a retract of a U-relative I-cell map, which is also a V-relative I-cell map. Weak equivalence is the absolute Hom/H0 condition. Finite latching colimits of Δ are preserved, so every resolution latching map remains cofibrant after enlargement.

## Depends on

- [The unpointed DG-category model structure](tabuada-dg-category-model.md)
- [The simplex Reedy structure and its native latching index](../../../../Topology/homotopical-algebra/model-category-development/reedy-diagram-models/simplex-reedy-and-latching-index.md)

## Proof depends on

- [Limits and colimits of small DG categories](dg-category-limits-and-colimits.md)
- [Generating cells for the unpointed DG-category model](dg-category-generating-cells.md)

## Sources

- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae 167 (2007), 615–667, DOI 10.1007/s00222-006-0025-y — [source edition](https://arxiv.org/pdf/math/0408337v7), §2, pp9–10, the identical generating sets for U⊂V and the universe invariance of the DG model.
- Gonçalo Tabuada, Une structure de catégorie de modèles de Quillen sur la catégorie des dg-catégories, C. R. Math. Acad. Sci. Paris 340 (2005), 15–19, DOI 10.1016/j.crma.2004.11.007 — [source edition](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.11.007.pdf), §2, finite generating DG categories, pp16–17.
