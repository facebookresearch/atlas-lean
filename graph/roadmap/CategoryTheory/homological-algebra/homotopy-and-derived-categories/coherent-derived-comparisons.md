# Coherent homotopy and derived comparisons

Resolution comparisons, reindexing, coefficient functors and totalization interact through
chain maps, homotopies and localization. Identity, composition and natural-transformation
laws distinguish equality of chain maps from specified homotopies and equality in a derived
category. Degree shifts and tensor signs are part of these mathematical comparisons.

Exact functors transport connecting morphisms. Preservation of a particular diagram's
limits or colimits is an additional condition when that comparison uses them. Bounded
resolution comparisons and the unbounded model theory have distinct computation hypotheses.

## Expansion

The comparisons organize commuting mathematical operations.
Distinguish chain-level commutation, specified homotopy and equality after localization.
Include exact-functor transport of connecting maps and indexing comparisons, with shape-wise
limit preservation stated separately from exactness. The exact and bounded comparisons
provide their own starting points. The unbounded extension also uses
[unbounded resolution models](unbounded-resolution-methods.md).

### Canonical reader and coefficient squares

Use the original resolution, cochain or Postnikov reader in each source/target comparison.
A source functor that is exact need not preserve injectives: construct its canonical
comparison map under the original hypotheses, and earn any isomorphism from the applicable
acyclicity or model-computation criterion. Identity and successive composition refer to
those same maps.

Coordinate translation and finite-start restriction form a separate native comparison
square. Develop its zero, repeated-translation, inverse-reader and arbitrary-Hom laws.
Exact target-functor transport through an infinity construction also retains the actual
countable limit and colimit preservation conditions. Noninvertible coefficient maps
remain morphisms in these squares.

## Depends on

- [The derived category](derived-category.md)
- [Unbounded resolution methods](unbounded-resolution-methods.md)

## Proof depends on

- [Homology comparison of totalized model isomorphisms](../complexes-and-homology/transporting-bicomplex-models-through-totalizati/homology-nat-iso-of-nat-iso.md)
- [The homology-preserving functor comparison](../complexes-and-homology/functors-preserving-homology/map-homological-complex-homology-iso.md)

## Publication supplement

15 December 2026. Public source for [coordinate readouts](https://github.com/facebookresearch/atlas-lean/pull/54726),
[exact target infinity transport](https://github.com/facebookresearch/atlas-lean/pull/54731)
and [supplied model comparisons](https://github.com/facebookresearch/atlas-lean/pull/54727)
adds original-map comparison strands. Native validation is pending; coordinate/restart
interoperability keeps its own canonical-map and naturality criteria.

Further source supplement, 15 December 2026: [coordinate/restart interoperability](https://github.com/facebookresearch/atlas-lean/pull/54744)
retains the original native infinity maps in both operation orders, and
[right tensor coefficient transport](https://github.com/facebookresearch/atlas-lean/pull/54745)
retains the original derived maps and lifted bimodule coordinates. Native validation is
pending; the existing model and convergence hypotheses remain unchanged.

## Sources

- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “The Derived Category”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Derived Categories and Derived Functors](https://doi.org/10.1007/978-3-662-12492-5_3), [Triangulated Categories](https://doi.org/10.1007/978-3-662-12492-5_4).


## Further public source, 15 December 2026

[Exact-target natural-transformation coherence](https://github.com/facebookresearch/atlas-lean/pull/54799)
adds mixed coefficient squares to the infinity comparisons. [Specified injective
models](https://github.com/facebookresearch/atlas-lean/pull/54795) and [supplied projective
family comparisons](https://github.com/facebookresearch/atlas-lean/pull/54811) retain
canonical model maps and endomorphism conjugation. Native validation is pending; the
existing canonical-map, naturality and model-computation criteria remain in force.


Additional public source, 15 December 2026: [specified-model duality](https://github.com/facebookresearch/atlas-lean/pull/54845)
and [coefficient comparison intertwining](https://github.com/facebookresearch/atlas-lean/pull/54846)
retain the original model and coefficient maps. Native validation is pending.
