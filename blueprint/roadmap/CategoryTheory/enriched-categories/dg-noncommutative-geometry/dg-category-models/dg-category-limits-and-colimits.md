# Limits and colimits of small DG categories

For a commutative ring R and a universe U, the category of U-small R-linear DG categories has U-small limits and colimits. Its initial object is the empty DG category; its terminal object has one object and zero Hom complex.

## Proof sketch

A limit uses the limit of object sets and the limits of the corresponding Hom complexes; projections define composition and identities. For a colimit, first form the colimit of object sets, take the free graded R-linear category on the diagram Hom complexes and quotient by the diagram, differential, unit and composition relations. Finite paths and U-small sums preserve the universe, and the resulting DG category has the required universal functor property. The empty and terminal cases follow from the same construction.

## Depends on

- [DGCat](../../../not-yet-classified/dgmodel-contracts/dgcat.md)

## Sources

- Gonçalo Tabuada, Une structure de catégorie de modèles de Quillen sur la catégorie des dg-catégories, C. R. Math. Acad. Sci. Paris 340 (2005), 15–19, DOI 10.1016/j.crma.2004.11.007 — [source edition](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.11.007.pdf), §1 and Theorem2.1, pp16–17, the unpointed category DCAT and empty initial object.
- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190 — [source edition](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), §4.2, Theorem4.1, p14; the complete ordinary category supporting the model structure.
