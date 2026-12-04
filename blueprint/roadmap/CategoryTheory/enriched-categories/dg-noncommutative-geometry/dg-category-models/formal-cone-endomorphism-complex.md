# The endomorphism DG algebra of a formal representable cone

For closed f:x→y in C, let A=C(−,x), B=C(−,y) and Cone(f̂)=B⊕A[1] in right DG modules. Put E_f=Hom_DGMod(Cone(f̂),Cone(f̂)). It is the matrix DG algebra of four shifted Hom complexes of C, with differential δH=d_fH−(−1)^|H|Hd_f. A DG functor p:C→D induces its entrywise cochain map $E_f→E_{pf}$.

## Construction

Construct the representable modules and their actual cone with differential matrix [d_B,f;0,−d_A]. Enriched Yoneda identifies the four matrix entries with the shifted Hom complexes of C. Matrix composition and the commutator differential supply the DG algebra; p preserves each entry map, composition and the cone differential.

## Depends on

- [Right Module](../../../not-yet-classified/dgquasi-functor-models/right-module.md)
- [Canonical Evaluation](../../../not-yet-classified/dgquasi-functor-models/canonical-evaluation.md)

## Proof depends on

- [Limits and colimits of DG modules](../projective-dg-module-models/dg-module-colimits.md)

## Sources

- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190 — [source edition](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), §§3.1–3.2, DG Hom and cone formulas, pp4–6.
- Gonçalo Tabuada, Une structure de catégorie de modèles de Quillen sur la catégorie des dg-catégories, C. R. Math. Acad. Sci. Paris 340 (2005), 15–19, DOI 10.1016/j.crma.2004.11.007 — [source edition](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2004.11.007.pdf), Lemma2.2, p18, the Yoneda cone and its endomorphism contraction.
