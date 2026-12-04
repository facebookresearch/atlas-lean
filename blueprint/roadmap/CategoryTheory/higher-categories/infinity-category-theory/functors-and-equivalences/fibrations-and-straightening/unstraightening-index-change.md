# Straightening and unstraightening commute with index change

For a simplicial functor G:C→D and phi:C[S]→C^op, the composite G^op∘phi defines
St_(G^op phi) ≅ G!∘St_phi, where G! is enriched left Kan extension and G* is
restriction. The adjoint comparison is Un_(G^op phi) ≅ Un_phi∘G*.

## Proof sketch

The defining enriched colimit yields the source straightening formula. Enriched left Kan
extension is left adjoint to restriction, so taking the corresponding mate gives the
unstraightening formula with its naturality.

## Depends on

- [Marked straightening and unstraightening are Quillen equivalent](marked-straightening-is-a-quillen-equivalence.md)
- [Projective model structure on simplicial enriched diagrams](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/enriched-diagrams-and-rectification/projective-simplicial-presheaf-model-structure.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 3.2.1.4(3).
