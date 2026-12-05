# Enriched diagrams present the coherent functor infinity-category

Let S be a small simplicial set, C a small simplicial category, and u:C[S] → C a
simplicial equivalence. If A is a combinatorial simplicial model category and U is a
C-chunk, the induced map N_hc((U^C)°) → Fun(S,N_hc(U°)) is a categorical equivalence.
The diagram category uses the projective model structure; the same comparison holds with
the injective model structure.

## Proof sketch

Pass to small compatible chunks, using their filtered union and preservation of
categorical equivalences. The Bergner–Joyal comparison identifies the functor
quasi-category with a derived exponential, and the enriched diagram evaluation
comparison identifies N_hc((U^C)°) with that exponential.

## Depends on

- [A chunk compatible with a simplicial index](simplicial-index-chunk.md)
- [Homotopy-coherent realization of a simplicial set](../coherent-nerve-and-enrichment/coherent-realization.md)
- [Homotopy-coherent nerve](../coherent-nerve-and-enrichment/homotopy-coherent-nerve.md)
- [Functor objects into quasi-categories are quasi-categories](../quasi-categories-and-functors/functor-object-is-quasi-category.md)

## Proof depends on

- [Projective model structure on simplicial enriched diagrams](projective-simplicial-presheaf-model-structure.md)
- [Quillen equivalences](../../../../homotopical-algebra/quillen-equivalences-and-their-recognition/is-quillen-equivalence.md)
- [Bergner and Joyal presentations are Quillen equivalent](../model-structures-and-fibrations/bergner-joyal-quillen-equivalence.md)
- [Enriched evaluation presents the derived diagram mapping object](enriched-diagram-evaluation-comparison.md)
- [Small compatible chunks exist](small-compatible-chunks-exist.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 4.2.4.4 and Remark 4.2.4.5, complete proof.
