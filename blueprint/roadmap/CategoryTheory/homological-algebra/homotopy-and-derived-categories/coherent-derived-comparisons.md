# Coherent homotopy and derived comparisons

Resolution comparisons, reindexing, coefficient functors and totalization interact through
chain maps, homotopies and localization. Identity, composition and natural-transformation
laws distinguish equality of chain maps from specified homotopies and equality in a derived
category. Degree shifts and tensor signs are part of these mathematical comparisons.

Exact functors transport connecting morphisms. Preservation of a particular diagram's
limits or colimits is an additional condition when that comparison uses them. Bounded
resolution comparisons and the unbounded model theory have distinct computation hypotheses.

## Expansion

Separate the comparison into results on fixed inputs before combining the operations.

1. Construct an augmented chain map from a degreewise projective source into an exact
   augmented target. State precisely which target augmentations are epimorphic and which
   exactness conditions permit the lift. Prove the augmentation square from the constructed
   map; target projectivity is required only where the argument uses it.
2. Fix the two endpoint maps of short exact rows and the middle augmentation equation.
   Construct the strict middle comparison, then compare its class modulo homotopies whose
   left and right endpoint restrictions vanish. Source splittings, retractions, projectivity
   and target exactness are explicit inputs to the extension argument. An endpoint-zero
   homotopy does not by itself impose the additional augmentation equation.
3. Transport the actual chain maps and homotopies through an additive coefficient functor.
   State preservation of the particular limits, colimits or model properties needed by that
   transport. Keep the resulting endpoint equations and degree shifts explicit.
4. Prove identity, composition and natural-transformation laws at the appropriate level:
   literal chain-map equality, specified relative homotopy, or equality after localization.
   A choice-independent class is not a claim that all chosen strict maps are equal.

## Completion criteria

Each comparison result contains the actual map and its two endpoint squares and augmentation
square. Its uniqueness theorem identifies the allowed homotopy relation, and its transport
laws retain the chosen coefficient and indexing maps. Concrete cases detect a nonzero
remaining matrix corner, a nonidentity scalar map and a relative homotopy with a nonzero
component. Without augmentation compatibility, a negative control distinguishes equal
endpoint maps from equal middle classes.
An isomorphism or comparison equation supplied as an input does not establish its construction.
The unbounded model prerequisites remain those of
[unbounded resolution methods](unbounded-resolution-methods.md).

## Depends on

- [Cochain complexes](../../../HomologicalAlgebra/complexes-and-homology/cochain-complex.md)
- [The derived category](derived-category.md)
- [Unbounded resolution methods](unbounded-resolution-methods.md)

## Proof depends on

- [Homology comparison of totalized model isomorphisms](../../../HomologicalAlgebra/complexes-and-homology/transporting-bicomplex-models-through-totalizati/homology-nat-iso-of-nat-iso.md)
- [The homology-preserving functor comparison](../../../HomologicalAlgebra/complexes-and-homology/functors-preserving-homology/map-homological-complex-homology-iso.md)

## Sources

- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “The Derived Category”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Derived Categories and Derived Functors](https://doi.org/10.1007/978-3-662-12492-5_3), [Triangulated Categories](https://doi.org/10.1007/978-3-662-12492-5_4).
