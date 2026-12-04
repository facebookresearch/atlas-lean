# Generating cells for the unpointed DG-category model

For a cochain sphere S_q=R in degree q, let $D_q=Cone(id_{S_q})$, with degrees q−1,q and identity differential, and i_q:S_q→D_q the upper-degree inclusion. For a complex V, U(V) has two objects, diagonal Hom R, forward Hom V and reverse Hom zero. Let B=U(0), I={∅→A_R}∪{U(i_q):q∈Z} and J={A_R→K_R}∪{B→U(D_q):q∈Z}. These are small families.

## Construction

Use the free two-object enrichment with no composable nonidentity paths except the given Hom. Unit multiplication defines its composition. Each cochain map induces the corresponding DG functor. The cone convention is explicit and the integer indexing retains every cochain degree.

## Depends on

- [The DG interval of a homotopy equivalence](dg-homotopy-equivalence-interval.md)
- [DGCat](../../../not-yet-classified/dgmodel-contracts/dgcat.md)

## Sources

- Gonçalo Tabuada, Une structure de catégorie de modèles de Quillen sur la catégorie des dg-catégories, C. R. Math. Acad. Sci. Paris 340 (2005), 15–19, DOI 10.1016/j.crma.2004.11.007 — [source edition](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.11.007.pdf), §2 and English version, pp15–17, Q,S(n),R(n),F. The disk is normalized by its cone definition, with all integers retained.
