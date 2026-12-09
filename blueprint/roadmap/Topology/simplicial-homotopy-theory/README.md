# Simplicial homotopy theory

A simplicial construction starts with the simplex category $\Delta$: its objects are the finite ordinals $[n]$, and its maps are order-preserving. A simplicial object is a contravariant diagram on $\Delta$; a cosimplicial object is covariant. The [generators-and-relations presentation](generators-and-relations-equivalence/README.md) explains how the maps of $\Delta$ are built from coface and codegeneracy maps. This is useful when a construction is easier to specify on those operators than on an arbitrary order-preserving map.

Simplicial sets are the set-valued case. Their simplices can be glued into a space by geometric realization, but some simplicial sets carry information that realization does not preserve. In the [nerve of a category](nerve-of-category.md), an $n$-simplex is a string of $n$ composable arrows. The [nerve homotopy constructions](nerve-homotopies/README.md) show how natural transformations produce simplicial homotopies, whose realizations are ordinary homotopies.

For spaces, start with [Simplicial Methods](../homotopical-algebra/simplicial-methods/README.md): it takes you from simplicial sets and realization to Kan complexes, which fill all horns. The [walking-arrow example](../homotopical-algebra/simplicial-methods/README.md#the-walking-arrow) shows why filling only inner horns is different: the nerve of the walking arrow realizes to a contractible interval, but still records a noninvertible arrow. For the categorical interpretation of inner horns, read [Quasicategories](../../CategoryTheory/infinity-categories/quasicategories/README.md); the [comparison guide](development-route/README.md) points to the other higher-category presentations.

The entries below include simplex combinatorics, marked simplicial sets, augmented data and explicit homotopies. For example, the [extra-degeneracy entry](extra-degeneracy.md) is a starting point when a contraction is given by an additional degeneracy compatible with the augmented faces. For model structures and derived constructions rather than particular simplicial constructions, continue to [Homotopy Theory](../homotopical-algebra/README.md).

- [Nerve of a category](nerve-of-category.md)
- [Augmented data reversal](augmented-data-reversal/README.md)
- [Augmented data to augmented simplicial objects](augmented-data-to-augmented-simplicial-objects/README.md)
- [Colimits of marked simplicial sets](colimits-of-marked-simplicial-sets/README.md)
- [Data Augmented](data-augmented/README.md)
- [Data Extra To Simplicial](data-extra-to-simplicial/README.md)
- [Data Iso](data-iso/README.md)
- [Data Right Extra Degeneracy](data-right-extra-degeneracy/README.md)
- [Delta Chain](delta-chain/README.md)
- [Evaluation and reindexing of functor-valued simplicial data](evaluation-and-reindexing-of-functor-valued-simp/README.md)
- [Generators-and-relations equivalence](generators-and-relations-equivalence/README.md)
- [Marked simplicial sets](marked-simplicial-sets/README.md)
- [Nerve homotopies](nerve-homotopies/README.md)
- [Right extra degeneracies for augmented simplicial objects](right-extra-degeneracies-for-augmented-simplicia/README.md)
- [Simplex reversal for simplicial data](simplex-reversal-for-simplicial-data/README.md)
- [Simplicial data to simplicial objects](simplicial-data-to-simplicial-objects/README.md)
- [To Simplicial](to-simplicial/README.md)
- [Data-level left extra degeneracy](extra-degeneracy.md)
- [Undecidable problems for complexes and maps](undecidable-problems-for-complexes-and-maps/README.md)
- [Street nerve detection of Thomason weak equivalences in all supplied dimensions](street-nerve-detection-all-strict-dimensions.md)
- [Higher-category development route](development-route/README.md)
