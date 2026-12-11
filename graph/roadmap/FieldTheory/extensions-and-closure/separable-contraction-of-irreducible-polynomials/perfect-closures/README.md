# Perfect closures

A field of characteristic $p>0$ can be made perfect by adjoining successive $p$th roots. For a commutative ring the stage construction still works, but treating the stages as nested subrings can lose information: the original ring may have nilpotents. The pages below use classes in the direct limit and distinguish equality in general from the shorter test for a reduced ring.

## Elements and equality

- [The perfect closure as a quotient of Frobenius stages](frobenius-colimit.md)
- [Equality in the perfect closure at a sufficiently late stage](equality-after-a-later-stage.md)
- [The equality test over a reduced base ring](equality-over-a-reduced-ring.md)

## Ring operations and the initial stage

- [Addition of representatives at different Frobenius stages](adding-stage-representatives.md)
- [Multiplication of representatives at different Frobenius stages](multiplying-stage-representatives.md)
- [The canonical map from a ring to its perfect closure](stage-zero-map.md)
- [Iterated Frobenius recovers the initial-stage image](returning-to-stage-zero.md)

## Perfection and the mapping property

- [Frobenius on the perfect closure is bijective](frobenius-is-bijective.md)
- [The perfect closure is reduced](no-nonzero-nilpotents.md)
- [Extending homomorphisms from a ring to its perfect closure](extension-to-perfect-targets.md)

## Related results

- [Perfect field](https://github.com/facebookresearch/atlas-lean/blob/ef26e3023e306ae996d1c89067bd85e724ef0857/graph/roadmap/FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [The purely inseparable elements form an intermediate field](https://github.com/facebookresearch/atlas-lean/blob/d29070791b14256d379fbbebeb4f049b7d76d3c1/graph/roadmap/FieldTheory/extensions-and-closure/purely-inseparable-extensions-basics/relative-pure-closure.md)
- [Maps into a perfect field extend uniquely across a purely inseparable extension](https://github.com/facebookresearch/atlas-lean/blob/d29070791b14256d379fbbebeb4f049b7d76d3c1/graph/roadmap/FieldTheory/extensions-and-closure/purely-inseparable-extensions-basics/extension-to-perfect-targets.md)
- [The Frobenius power endomorphism](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)
- [Injectivity of Frobenius iterates in a reduced ring](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/reduced-rings.md)

## Sources

- A. Bertapelle and C. D. González-Avilés, [*On the perfection of schemes*](https://arxiv.org/pdf/1611.02060v1), arXiv:1611.02060v1 (7 November 2016), §4, (4.1)–(4.3), (4.7) and Remark 4.8, pp. 11–12; Lemma 4.22 and its proof, pp. 15–16.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 046W](https://stacks.math.columbia.edu/tag/046W), the field construction by successive Frobenius maps, and [Tag 046X](https://stacks.math.columbia.edu/tag/046X), its field-theoretic terminology.
