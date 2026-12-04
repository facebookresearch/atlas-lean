# Cofibrant DG categories have projectively cofibrant Hom complexes

For a cofibrant DG category C over commutative R, every Hom complex C(x,y) is projectively cofibrant as a cochain complex of R-modules.

## Proof sketch

An I-cell DG category from ∅ is graded-free on its added Hom generators; each generator differential is a finite word in earlier generators. Its path-word Hom basis has a well-founded multiset ordering of generator stages, and the differential lowers that ordering. This gives a semi-free cochain filtration, so lifting against a surjective quasi-isomorphism is solved one basis element at a time by the sphere/disk lifting property. A cofibrant C is a retract of its I-cell replacement; each C(x,y) is the corresponding Hom-complex retract, preserving that lifting property.

## Depends on

- [The unpointed DG-category model structure](tabuada-dg-category-model.md)

## Proof depends on

- [Functorial cofibrant DG-category augmentations](functorial-cofibrant-dg-category-replacement.md)
- [Generating cells for the unpointed DG-category model](dg-category-generating-cells.md)
- [Lifting against DG cells detects projective fibrations](../projective-dg-module-models/dg-cell-lifting-classification.md)

## Sources

- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae 167 (2007), 615–667, DOI 10.1007/s00222-006-0025-y — [source edition](https://arxiv.org/pdf/math/0408337v7), Proposition2.3(3) and its generating-cell proof sketch, pp10–11.
- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190 — [source edition](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), Theorem4.1 and its cofibrant-replacement discussion, p14.
