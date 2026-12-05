# Quasi-coherent categories compare under compatible affine model equivalences

Suppose two chosen affine infinity-categories are equivalent, their spectral prestacks X
and Xprime correspond, and the full module/base-change diagrams correspond by a coherent
symmetric monoidal natural equivalence. Then their right-Kan quasi-coherent categories
D_qc(X) and D_qc(Xprime) are equivalent as full symmetric monoidal infinity-categories.

## Proof sketch

The given affine and prestack equivalences induce an equivalence of affine
overcategories. Reindex the defining limit along that equivalence and apply the
pointwise equivalence of coefficient diagrams. The same argument in symmetric monoidal
categories retains tensor and unit coherence.

## Depends on

- [Quasi-coherent infinity-category of a spectral prestack](spectral-quasi-coherent-infinity-category.md)
- [Categorical equivalence is full faithfulness and essential surjectivity](../../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-equivalence-criterion.md)

## Proof depends on

- [Cofinal reindexing preserves infinity-categorical colimits](../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/cofinality-colimit-invariance.md)

## Sources

- Dennis Gaitsgory and Nick Rozenblyum, A Study in Derived Algebraic Geometry, Volume I, AMS Mathematical Surveys and Monographs 221.1 (2017), Chapter I.3 — [checked edition](https://people.mpim-bonn.mpg.de/gaitsgde/Book/QCoh.pdf), §1.1.4, the defining limit.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 4.1.1.8, invariance under cofinal reindexing, applied to an indexing equivalence.
