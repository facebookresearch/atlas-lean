# DG I-injectives are exactly native trivial fibrations

A DG functor is I-injective exactly when it is surjective on objects and each Hom map is a surjective quasi-isomorphism. This is exactly the native IsTrivialFibration predicate.

## Proof sketch

The empty-to-one-object lifting test gives object surjectivity. The two-object sphere/disk squares reduce to the cochain lifting classification. A native trivial fibration has Hom surjective quasi-isomorphisms; H0 essential surjectivity and its isofibration lift turn every target object into a strict image. Conversely object surjectivity and the H0 Hom isomorphisms lift every specified H0 isomorphism and give quasi-equivalence, proving the native conjunction.

## Depends on

- [Generating cells for the unpointed DG-category model](dg-category-generating-cells.md)
- [Is Trivial Fibration](../../../not-yet-classified/dgmodel-contracts/is-trivial-fibration.md)

## Proof depends on

- [Lifting against DG cells detects projective fibrations](../projective-dg-module-models/dg-cell-lifting-classification.md)
- [Free DG modules and evaluation](../projective-dg-module-models/free-dg-module-evaluation.md)

## Sources

- Gonçalo Tabuada, Une structure de catégorie de modèles de Quillen sur la catégorie des dg-catégories, C. R. Math. Acad. Sci. Paris 340 (2005), 15–19, DOI 10.1016/j.crma.2004.11.007 — [source edition](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.11.007.pdf), Lemma 2.3, p. 19, states I-inj=Surj=J-inj∩W.
- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190 — [source edition](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), Theorem 4.1, p. 14 of the author copy, for the fibration and quasi-equivalence characterizations.
- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae 167 (2007), 615–667, DOI 10.1007/s00222-006-0025-y — [source edition](https://arxiv.org/pdf/math/0408337v7), Definition2.1, pp9–10, fibration and quasi-equivalence conditions.
