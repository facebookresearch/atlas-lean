# The unpointed DG-category model structure

For a commutative ring R, U-small R-linear DG categories have the cofibrantly generated Tabuada model structure with I,J as stated. Weak equivalences are quasi-equivalences; fibrations are the native degreewise-Hom-surjection and H0-isofibration predicate; trivial fibrations are the native IsTrivialFibration predicate; cofibrations are lifting against those trivial fibrations. The model has functorial factorizations and every object is fibrant.

## Proof sketch

Use DG limits/colimits, quasi-equivalence saturation, generating-domain smallness and J-cell weak equivalences. The generating J maps are I-cofibrations; the I/J lifting classifications give I-inj=J-inj∩W and identify all native predicates. The recognition theorem constructs the full model and its functorial factorizations. The terminal functor always has the Hom and H0 lifting properties, so all objects are fibrant.

## Depends on

- [Generating cells for the unpointed DG-category model](dg-category-generating-cells.md)
- [Is Fibration](../../../not-yet-classified/dgmodel-contracts/is-fibration.md)
- [Is Trivial Fibration](../../../not-yet-classified/dgmodel-contracts/is-trivial-fibration.md)
- [Dg Cofibrations](../../../not-yet-classified/cosimplicial-dgmapping-models/dg-cofibrations.md)
- [An ordinary model-category structure](../../../../Topology/homotopical-algebra/model-category-development/model-and-enriched-tensor-foundations/ordinary-model-category.md)

## Proof depends on

- [Limits and colimits of small DG categories](dg-category-limits-and-colimits.md)
- [DG quasi-equivalences satisfy two-out-of-three and retract closure](dg-quasi-equivalences-two-out-of-three.md)
- [DG generating domains are finitely presentable](dg-category-generators-are-small.md)
- [Relative J-cell DG functors are quasi-equivalences](dg-j-cell-weak-equivalences.md)
- [The DG J-generators are finite I-cell cofibrations](dg-j-generators-are-i-cofibrations.md)
- [DG I-injectives are exactly native trivial fibrations](dg-i-injective-trivial-fibrations.md)
- [DG J-injectives are exactly native fibrations](dg-j-injective-fibrations.md)
- [Recognition of a cofibrantly generated model structure](../../../../Topology/homotopical-algebra/model-category-development/model-structure-recognition/cofibrantly-generated-model-recognition.md)

## Sources

- Gonçalo Tabuada, Une structure de catégorie de modèles de Quillen sur la catégorie des dg-catégories, C. R. Math. Acad. Sci. Paris 340 (2005), 15–19, DOI 10.1016/j.crma.2004.11.007 — [source edition](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.11.007.pdf), Theorem2.1 and Remark1, p17; Lemmas2.2–2.3, pp17–19, actual published unpointed construction.
- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190 — [source edition](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), Theorem4.1, p14, full commutative-ring model and fibration formula.
- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae 167 (2007), 615–667, DOI 10.1007/s00222-006-0025-y — [source edition](https://arxiv.org/pdf/math/0408337v7), Definition2.1, pp9–10, model and universe conventions.
