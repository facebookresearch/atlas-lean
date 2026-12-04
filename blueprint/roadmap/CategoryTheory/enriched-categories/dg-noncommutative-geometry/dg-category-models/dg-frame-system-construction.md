# Construction of functorial augmented DG frame systems

For every commutative ring R, there exists a native DGFrameSystem R. For every small DG category C its frame Γ(C) has the actual augmentation to const(C), all components quasi-equivalences, chosen universal proper-face latching cocones and native DG-cofibration latching maps in every degree. Its maps on DG functors satisfy the stated augmentation, identity and composition laws.

## Proof sketch

Apply the functorial augmented Reedy construction to the unpointed DG model. The source cofibrations are exactly the native square-lifting property, and the simplex latching index is the literal native proper-face index. The resulting model weak equivalences and latching cocones therefore fill every CosimplicialResolution and DGFrame field. Functoriality fills each DGFrameSystem map law. In particular Γ⁰ is cofibrant even when C is not; a constant resolution is not used.

## Depends on

- [DGFrame System](../../../not-yet-classified/cosimplicial-dgmapping-models/dgframe-system.md)
- [DGFrame](../../../not-yet-classified/cosimplicial-dgmapping-models/dgframe.md)
- [Cosimplicial Resolution](../../../not-yet-classified/cosimplicial-dgmapping-models/cosimplicial-resolution.md)

## Proof depends on

- [The unpointed DG-category model structure](tabuada-dg-category-model.md)
- [Functorial augmented Reedy cofibrant resolutions](../../../../Topology/homotopical-algebra/model-category-development/reedy-diagram-models/augmented-cosimplicial-cofibrant-resolution.md)
- [The simplex Reedy structure and its native latching index](../../../../Topology/homotopical-algebra/model-category-development/reedy-diagram-models/simplex-reedy-and-latching-index.md)

## Sources

- Gonçalo Tabuada, Une structure de catégorie de modèles de Quillen sur la catégorie des dg-catégories, C. R. Math. Acad. Sci. Paris 340 (2005), 15–19, DOI 10.1016/j.crma.2004.11.007 — [source edition](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.11.007.pdf), Theorem2.1 and Remark1, p17, actual DG model.
- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Theorem5.2.5 and §§5.2–5.4, pp123–132, functorial Reedy/frame construction.
- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae 167 (2007), 615–667, DOI 10.1007/s00222-006-0025-y — [source edition](https://arxiv.org/pdf/math/0408337v7), §4, cosimplicial resolution functor before Theorem4.2, pp17–18.
