# Classifier for relatively compact maps

For every infinity-topos X and every sufficiently large regular cardinal κ, there exists
a map U_κ → V_κ classifying relatively κ-compact maps: pullback induces an equivalence
from Map_X(T,V_κ) to the core of the full subcategory of X_/T on relatively κ-compact
maps. The cardinal bound is part of the theorem; a classifier for all maps is not
asserted.

## Proof sketch

All morphisms of an infinity-topos form a local class. The source restricts this class
to relatively κ-compact maps, chooses κ large enough for the required compactness under
pullbacks, and proves that the resulting local class has essentially small fibres. The
representability criterion for the classifying presheaf then gives its classifier.

## Depends on

- [Infinity-topos](../presentations-and-descent/infinity-topos.md)
- [Relatively kappa-compact map](relatively-kappa-compact-map.md)
- [Mapping Space](../../../../Topology/not-yet-classified/stable-infinity-mapping-spaces/mapping-space.md)
- [Core](../../../../Topology/not-yet-classified/quasicategorical-models/core.md)

## Proof depends on

- [Slices of an infinity-topos satisfy descent](../presentations-and-descent/infinity-topos-descent.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Definition 6.1.6.1, Proposition 6.1.6.7 and Theorem 6.1.6.8.
