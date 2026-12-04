# Adjoining a homotopy-equivalent DG object is a quasi-equivalence

For any object x∈C, the pushout of A_R→K_R adjoining an object homotopy equivalent to x is a quasi-equivalence from C.

## Proof sketch

First adjoin a free closed arrow s:x→h. In representable modules add its cone, then freely adjoin a degree−1 contraction of that cone. The interval/cone correspondence identifies the required pushout with the full subcategory on the original objects and h. Filter Hom by the number of contraction factors; every positive quotient contains Hom(z,Cone(ŝ)) for an old object z. This is the cone of the isomorphism Hom(z,x)→Hom(z,h) in the free-arrow category, so it is contractible. Finite filtration induction and filtered exactness give full quasi-faithfulness on old objects. The new h is H0 equivalent to x, giving essential surjectivity.

## Depends on

- [Generating cells for the unpointed DG-category model](dg-category-generating-cells.md)
- [DG intervals are specified contractions of representable cones](dg-interval-cone-contraction.md)

## Proof depends on

- [Limits and colimits of DG modules](../projective-dg-module-models/dg-module-colimits.md)
- [Limits and colimits of small DG categories](dg-category-limits-and-colimits.md)

## Sources

- Gonçalo Tabuada, Une structure de catégorie de modèles de Quillen sur la catégorie des dg-catégories, C. R. Math. Acad. Sci. Paris 340 (2005), 15–19, DOI 10.1016/j.crma.2004.11.007 — [source edition](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.11.007.pdf), Lemma2.2, p18, L0/L1/L2, Yoneda cone and word-length filtration. Essential surjectivity uses the new equivalence; the object map is not an identity.
