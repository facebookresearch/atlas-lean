# DG J-injectives are exactly native fibrations

A DG functor p:C→D is J-injective exactly when it is degreewise surjective on every Hom complex and is an H0 isofibration with the specified object and isomorphism images. These are exactly the native IsFibration fields.

## Proof sketch

The disk tests give Hom epimorphisms, and the interval test lifts every H0 equivalence. Conversely lift its object/isomorphism class by the native isofibration condition. Correct a closed representative f_C using degree−1 Hom surjectivity so that pf_C=f_D exactly. Both formal cones are contractible. Their endomorphism map is entrywise surjective and a quasi-isomorphism because both endomorphism complexes are acyclic. The cochain sphere/disk lifting property then lifts the supplied contraction with prescribed boundary 1. Its matrix entries give the complete strict interval functor lift with exact images, including both homotopies and their coherence generator.

## Depends on

- [Generating cells for the unpointed DG-category model](dg-category-generating-cells.md)
- [Is Fibration](../../../not-yet-classified/dgmodel-contracts/is-fibration.md)

## Proof depends on

- [DG intervals are specified contractions of representable cones](dg-interval-cone-contraction.md)
- [Endomorphisms of a contractible DG cone are acyclic](contractible-cone-endomorphisms-are-acyclic.md)
- [Lifting against DG cells detects projective fibrations](../projective-dg-module-models/dg-cell-lifting-classification.md)

## Sources

- Gonçalo Tabuada, Une structure de catégorie de modèles de Quillen sur la catégorie des dg-catégories, C. R. Math. Acad. Sci. Paris 340 (2005), 15–19, DOI 10.1016/j.crma.2004.11.007 — [source edition](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.11.007.pdf), Remark1, p17, full fibration formula; interval/cone construction in Lemma2.2, p18. Explicit strict lifting derivation.
- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190 — [source edition](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), Theorem4.1, p14, the same full fibration characterization.
- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae 167 (2007), 615–667, DOI 10.1007/s00222-006-0025-y — [source edition](https://arxiv.org/pdf/math/0408337v7), Definition2.1(4), pp9–10, specified H0 lifting and Hom epimorphisms.
