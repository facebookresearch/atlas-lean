# DG intervals are specified contractions of representable cones

DG functors K_R→C are equivalently object pairs x,y, a closed f:x→y and a specified degree−1 contraction H of Cone(f̂), with δH=1. Every H0 equivalence f admits such a contraction.

## Proof sketch

The matrix H=[−r_y,−t;g,r_x] satisfies δH=1 exactly when the interval relations hold, so reading its entries gives the inverse correspondence. For an H0 equivalence, choose g,r_x,r_y. The cycle fr_x−r_yf can be made a boundary by modifying r_x by a closed degree−1 endomorphism, because postcomposition with f is onto H−1. Choose its degree−2 primitive t. The resulting matrix is the required contraction.

## Depends on

- [The DG interval of a homotopy equivalence](dg-homotopy-equivalence-interval.md)
- [The endomorphism DG algebra of a formal representable cone](formal-cone-endomorphism-complex.md)

## Proof depends on

- [H0 equivalences give homotopy equivalences of DG Hom complexes](dg-h-zero-equivalence-homotopies.md)

## Sources

- Gonçalo Tabuada, Une structure de catégorie de modèles de Quillen sur la catégorie des dg-catégories, C. R. Math. Acad. Sci. Paris 340 (2005), 15–19, DOI 10.1016/j.crma.2004.11.007 — [source edition](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.11.007.pdf), Lemma2.2, p18, the interval represents a closed arrow and a contraction of its Yoneda cone; explicit cochain matrix derivation.
- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190 — [source edition](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), §3.1, cone and Hom-complex conventions.
