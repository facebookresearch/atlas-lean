# Marked straightening and unstraightening are Quillen equivalent

For a small simplicial set S, a small simplicial category C and phi:C[S]→C^op, marked
straightening St_phi is left adjoint to Un_phi between the Cartesian model on marked
simplicial sets over S and the projective model on C-indexed marked simplicial sets.
This is a Quillen adjunction, and it is a Quillen equivalence when phi is a Dwyer–Kan
equivalence; the derived unit and counit are then equivalences after the appropriate
replacements.

## Proof sketch

The source constructs St_phi from the coherent indexed simplex construction, proves its
colimit and cofibration properties, and analyzes the derived unit/counit first over
simplices. The base/index change formulas then reduce the general case to that simplex
analysis.

## Depends on

- [Homotopy-coherent realization of a simplicial set](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/coherent-nerve-and-enrichment/coherent-realization.md)
- [Dwyer–Kan equivalence of simplicial categories](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/coherent-nerve-and-enrichment/dwyer-kan-equivalence.md)
- [Projective model structure on simplicial enriched diagrams](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/enriched-diagrams-and-rectification/projective-simplicial-presheaf-model-structure.md)
- [Cartesian model structure on marked simplicial sets over a base](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/model-structures-and-fibrations/marked-cartesian-model-structure.md)
- [Cartesian marked models are simplicial for the sharp enrichment](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/model-structures-and-fibrations/marked-cartesian-simplicial-model-structure.md)

## Proof depends on

- [Fibrant marked objects are precisely naturally marked Cartesian fibrations](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/marked-cartesian-fibrant-object-criterion.md)

## Expansion

- The precise Cartesian marked target, its sharp simplicial enrichment and its projective diagram-model target are now separate nodes. Their marked-model recognition/lifting/pushout-product proof frontier remains explicitly not_ready; do not infer full readiness from the existence of target paths.

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Theorem 3.2.0.1 and §§3.2.1–3.2.4.
