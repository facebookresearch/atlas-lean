# The model structure on inverse Kan diagrams

The category of sSet towers K₀←K₁←… has the inverse Reedy model: weak equivalences and cofibrations are objectwise Kan-Quillen weak equivalences and monomorphisms; a fibration K→L has K₀→L₀ a Kan fibration and K_n→L_n×_(L_(n−1))K_(n−1) a Kan fibration for n>0.

## Proof sketch

The inverse indexing category has empty latching categories and its degree-n matching object is the previous stage. Construct factorizations inductively by factoring K_n→L_n×_(L_(n−1))Z_(n−1) in sSet. Lifts are obtained by the same matching pullback at each level. Matching trivial fibrations are equivalent to level trivial fibrations by induction and pullback closure, so these give both lifting systems. This is the full tower specialization of the source Reedy proof.

## Depends on

- [Simplicial model category](simplicial-model-category.md)

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs63, American Mathematical Society,1999 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Theorem5.2.5 and complete latching/matching induction proof, pp125–126.
