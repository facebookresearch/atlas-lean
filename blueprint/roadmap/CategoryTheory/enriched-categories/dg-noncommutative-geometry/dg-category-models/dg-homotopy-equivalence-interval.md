# The DG interval of a homotopy equivalence

Let A_R be the one-object DG category with endomorphism R in degree zero. Let K_R be the free graded R-linear category on x,y, closed degree-zero arrows f:x→y,g:y→x, degree−1 endomorphisms r_x,r_y, and t:x→y of degree−2, with dr_x=gf−1_x, dr_y=fg−1_y and dt=fr_x−r_yf. Its map F:A_R→K_R selects x.

## Construction

Extend these differentials by the graded Leibniz rule. They square to zero on each generator; for t the two terms cancel using the r relations. This defines the actual DG category and its object-selecting functor.

## Depends on

- [DGCat](../../../not-yet-classified/dgmodel-contracts/dgcat.md)

## Sources

- Gonçalo Tabuada, Une structure de catégorie de modèles de Quillen sur la catégorie des dg-catégories, C. R. Math. Acad. Sci. Paris 340 (2005), 15–19, DOI 10.1016/j.crma.2004.11.007 — [source edition](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.11.007.pdf), English version, pp15–16, and §2, p16, the complete interval K. Use the English identity 1_y in the r_y relation.
