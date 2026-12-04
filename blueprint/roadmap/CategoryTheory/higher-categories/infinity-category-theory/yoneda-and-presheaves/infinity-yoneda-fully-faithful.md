# The higher Yoneda embedding is fully faithful

For a U-small quasi-category C, the higher Yoneda embedding j:C → P_U(C) is fully faithful: for every x,y in C it induces an equivalence $Map_C(x,y) ≃ Map_{P_U(C)}(j(x),j(y))$.

## Proof sketch

Replace the coherent realization of C^op by the simplicial category obtained by applying Sing|−| to each mapping simplicial set. The projective enriched presheaf model presents P_U(C) by HTT Proposition 4.2.4.4. The map from C factors through the simplicially enriched Yoneda embedding, whose mapping objects are isomorphic by the enriched Yoneda lemma; transporting along the presentation equivalence gives the result.

## Depends on

- [The higher Yoneda embedding](infinity-yoneda-embedding.md)
- [Mapping Space](../../../../Topology/not-yet-classified/stable-infinity-mapping-spaces/mapping-space.md)

## Proof depends on

- [Projective model structure on simplicial enriched diagrams](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/enriched-diagrams-and-rectification/projective-simplicial-presheaf-model-structure.md)
- [The simplicially enriched Yoneda lemma](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/simplicial-enriched-yoneda.md)
- [Coherent nerves with Kan mapping objects are quasi-categories](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/coherent-nerve-and-enrichment/coherent-nerve-is-quasi-category.md)
- [Enriched diagrams present the coherent functor infinity-category](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/enriched-diagrams-and-rectification/enriched-diagram-functor-comparison.md)
- [The arrow-core fiber computes the derived mapping space](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/native-arrow-core-mapping-space-comparison.md)
- [Singular realization gives a locally Kan enriched replacement](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/coherent-nerve-and-enrichment/singular-realization-enriched-fibrant-replacement.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.1.3.1, complete proof, and Proposition 4.2.4.4.
