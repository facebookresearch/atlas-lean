# Research interfaces in homological algebra

The aim is a collection of general interfaces through which concrete homological
computations become specializations. Complexes, resolutions, derived functors and
filtrations should fit together through their natural maps and universal properties.
The same constructions should serve modules, diagrams and sheaves whenever their
categorical hypotheses hold.

Read alongside [resolutions and derived functors](../resolutions-and-derived-functors/README.md),
[complexes and homology](../complexes-and-homology/README.md),
[homotopy and derived categories](../homotopy-and-derived-categories/README.md), and
[spectral sequences](../spectral-sequences/README.md).

## Building blocks

[Cycles, images and homology sequences](../complexes-and-homology/canonical-cycles-image-and-homology-sequences/README.md)
connect exactness and explicit representatives.
[Functorial homology comparisons](../complexes-and-homology/functors-preserving-homology/README.md)
and [bicomplex transport](../complexes-and-homology/transporting-bicomplex-models-through-totalizati/README.md)
relate these constructions under coefficient functors and totalization.

[Comparison of resolutions](../resolutions-and-derived-functors/comparison-of-relative-resolutions/README.md),
[derivation of natural isomorphisms](../resolutions-and-derived-functors/left-derivation-of-natural-isomorphisms/README.md)
and [extension classification](../resolutions-and-derived-functors/classification-of-short-exact-extensions-by-ext/README.md)
connect concrete models to derived invariants. Their maps should be compatible with
changes of resolution, coefficients and indexing diagrams.

[Partial totalizations](../spectral-sequences/first-coordinate-partial-total-complexes/README.md)
and [their homology filtrations](../spectral-sequences/the-homology-filtration-of-a-partial-total-tower/README.md)
organize spectral calculations. Limit comparisons explain the additional conditions
needed when finite constructions are replaced by infinite towers.

## Development directions

The directions below describe scopes to decompose into individual constructions and
comparison theorems. Unbounded models support derived tensor and inverse systems;
derived-limit comparisons support the complete-filtration branch of convergence.
Higher extension operations also have a route through ordinary exact sequences and Ext.

- [Unbounded resolution models and total derivation](unbounded-resolution-models.md)
- [Derived balanced tensor and tensor–Hom](derived-tensor-hom.md)
- [Higher extensions and derived morphisms](higher-extensions.md)
- [Filtered convergence and comparison](filtered-convergence.md)
- [Derived inverse systems and completion](inverse-systems-completion.md)
- [Coherent homotopy and derived transport](coherent-derived-transport.md)
- [Sheaf and diagram-valued derivation](sheaf-diagram-generality.md)

## Interface quality

An interface should expose its actual comparison maps, naturality, identity and
composition laws, and computation hypotheses. General statements retain the distinctions
between left and right coefficients, bounded and unbounded objects, and exactness and
preservation of infinite limits. Independent object, morphism and coefficient universes
should remain available. Concrete examples should exercise nonzero maps, nonsplit
extensions, signs and nonflat coefficients where the hypotheses allow them.

## Sources

- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994.
- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, 1956.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003.
