# Homological algebra

This field collects categorical methods: homotopy and derived categories, spectral sequences, total complexes and sequential filtrations, and cochains and comparisons under exact functors. For the construction of complexes and their homology, start in [Complexes and homology](../../HomologicalAlgebra/complexes-and-homology/README.md). For projective and injective resolutions, Ext, and Tor, see [Resolutions and derived functors](../../HomologicalAlgebra/resolutions-and-derived-functors/README.md).

## Homotopy is not localization

In the homotopy category of complexes, chain-homotopic maps are identified. To form the derived category, one inverts quasi-isomorphisms. For a concrete difference, the sequence $0\to\mathbb Z\xrightarrow{\cdot n}\mathbb Z\to\mathbb Z/n\to 0$ for $n\ge 2$, regarded as an augmented complex, is acyclic, so it becomes isomorphic to zero in the derived category. It is not contractible: a contracting homotopy would split the surjection $\mathbb Z\to\mathbb Z/n$, and no such group homomorphism section exists. This is the same sequence used for the [resolution calculation](../../HomologicalAlgebra/README.md#one-resolution-two-computations), now with its quotient term retained in the complex.

Start with [Homotopy and derived categories](homotopy-and-derived-categories/README.md). For constructions that combine two differentials, follow [Total complexes and sequential filtrations](total-complexes-and-sequential-filtrations/README.md), then [Spectral sequences](spectral-sequences/README.md). The complexes and maps support the comparison. Even when $E_\infty$ identifies the associated graded of a filtered abutment, it need not determine the extensions.

## Sources

Charles A. Weibel, [*An Introduction to Homological Algebra*](https://www.cambridge.org/core/books/an-introduction-to-homological-algebra/AAA3F16482097015CD12D4376D505282), Chapters 5 and 10 for spectral sequences and the derived category. For the construction by inverting quasi-isomorphisms, see [Stacks, Definition 13.11.3](https://stacks.math.columbia.edu/tag/05RU).

## Contents

- [Homotopy and derived categories](homotopy-and-derived-categories/README.md)
- [Spectral sequences](spectral-sequences/README.md)
- [Total complexes and sequential filtrations](total-complexes-and-sequential-filtrations/README.md)
- [Cochains, category homology and exact functors](cochain-pairings-and-coefficient-comparisons/README.md)
- [Colimits after adjoining the fixed source to carrier diagrams](colimits-after-adjoining-the-fixed-source-to-car/README.md)
- [Degree decomposition by incoming and outgoing images](degree-decomposition-by-incoming-and-outgoing-im/README.md)
- [Degree decompositions of split complexes](degree-decompositions-of-split-complexes/README.md)
- [Classes of concrete module cycles](classes-of-concrete-module-cycles/README.md)
- [Degree maps from a self-homotopy of zero](degree-maps-from-a-self-homotopy-of-zero/README.md)
- [Functorial transport of split exact complexes](functorial-transport-of-split-exact-complexes/README.md)
- [Homology and degree objects of zero-differential complexes](homology-and-degree-objects-of-zero-differential/README.md)
- [Monoidal reconstruction of zero-differential complexes](monoidal-reconstruction-of-zero-differential-com/README.md)
- [Nonnegative support of under-category cokernels](nonnegative-support-of-under-category-cokernels/README.md)
- [Signed integer regrading and homology coordinates](signed-integer-regrading-and-homology-coordinate/README.md)
- [Split exact complexes and contracting homotopies](split-exact-complexes-and-contracting-homotopies/README.md)
- [Splittings transferred through homotopy retracts](splittings-transferred-through-homotopy-retracts/README.md)

- [Homological algebra: a graduate reading guide](curriculum/README.md)
- [Exact restriction of scalars](exact-restriction-of-scalars/README.md)
