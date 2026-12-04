# Cartesian model structure on marked simplicial sets over a base

For a small simplicial set S, marked simplicial sets over S have a left proper
combinatorial model structure whose cofibrations are underlying monomorphisms, whose
weak equivalences are Cartesian equivalences, and whose fibrations lift every morphism
that is both a cofibration and a Cartesian equivalence.

## Proof sketch

The source constructs a functorial marked replacement whose values are Cartesian
fibrations and tests equivalences fibrewise. This makes the weak-equivalence class
accessible with the required closure properties. The Kan mapping-object lifting test
gives pushout stability, and maps lifting all cofibrations are Cartesian equivalences.
The combinatorial recognition criterion then gives the stated model.

## Depends on

- [Marked simplicial set](../quasi-categories-and-functors/marked-simplicial-set.md)
- [Cartesian equivalence of marked simplicial sets](../quasi-categories-and-functors/cartesian-equivalence-of-marked-simplicial-sets.md)
- [Marked anodyne morphism](marked-anodyne-morphism.md)

## Expansion

- The source uses its combinatorial model-recognition criterion, marked-anodyne lifting/product lemmas, Kan restriction-map Lemma 3.1.3.6 and fibrewise equivalence Proposition 3.1.3.5. Those individual model-development supports are a retained dependency frontier, rather than an inferred consequence of naming a model structure.

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 3.1.3.7, complete recognition/replacement proof.
