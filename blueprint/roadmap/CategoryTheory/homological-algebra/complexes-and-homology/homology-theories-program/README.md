# Homology theories: models, operations, and comparison

Homology theories become useful together when their comparison maps retain the
structures that define them. A comparison of cyclic models should respect its
cyclic operator; a cotangent comparison should retain its coefficient maps; a
Chevalley–Eilenberg computation should explain how the Lie action descends through
an ideal. This program organizes those connections around their mathematical
constructions and hypotheses.

The starting objects are complexes with actual differentials, augmentations,
coaugmentations, products, coproducts, and filtrations. Resolution independence,
invariance, and convergence are conclusions about these objects. Their proofs
should characterize the maps on classes and commute with changes of coefficients.

## Expansion articles

- [DG twisting cochains and bar–cobar comparison](dg-twisting-and-bar-cobar.md)
  follows signed convolution through universal twisting maps to the adjunction
  unit and counit, with connective and complete comparison criteria.
- [Derived Hochschild homology, Morita invariance, and excision](derived-hochschild-morita-excision.md)
  treats algebra and bimodule models, derived enveloping algebras, inverse
  bimodule data, and the precise ideal condition needed for excision.
- [Mixed complexes, Connes maps, and cyclic totalizations](mixed-connes-sbi-cyclic.md)
  connects the ordinary SBI sequence with negative and periodic cyclic homology,
  retaining the products and completion conditions of the infinite totals.
- [Shuffle operations, Hodge pieces, and Harrison comparison](shuffle-hodge-harrison.md)
  separates chain operations and weight decompositions from rational comparison
  with André–Quillen homology.
- [Cotangent complexes and deformation obstructions](cotangent-and-deformation.md)
  constructs the cotangent object through polynomial models, then develops its
  transitivity, base change, and square-zero extension interpretation.
- [Lie coefficients and ideal filtrations](lie-coefficients-and-ideal-filtrations.md)
  organizes projective-Lie computation, coefficient and scalar maps, and the
  Hochschild–Serre filtration of the Chevalley–Eilenberg complex.

## Order of construction

The common foundations are derived tensor products, derived Hom, resolution
comparison, homology sequences, and filtered convergence. The individual theories
consume those constructions with their own algebraic structure.

| Construction | Input to later comparisons |
| --- | --- |
| Signed tensor and convolution | Actual Maurer–Cartan twisting maps and bar–cobar morphisms |
| Algebra and bimodule resolutions | Derived Hochschild objects and their model comparison |
| Mixed-complex maps and cyclic totalizations | SBI naturality and cyclic refinements of invariance |
| Polynomial cotangent models | Harrison comparison and square-zero extension classes |
| Shuffle operations on chains | Weight pieces and their compatibility with Connes maps |
| Projective CE resolutions and ideal actions | Enveloping-algebra computation and the Lie-extension spectral sequence |

The bar–cobar unit and counit criteria form one part of the program. The raw bar
construction and suitable algebra models suffice to begin derived Hochschild
homology; its definition does not wait for every bar–cobar equivalence criterion.
Likewise, polynomial cotangent models precede Harrison comparison, and the
Lie-extension filtration uses CE actions and spectral sequences directly.

## Mathematical boundaries

The ground ring for the DG and cyclic theories is commutative. Noncommutative
algebras retain left and right bimodule actions and their tensor order. Rational
Eulerian decompositions have their characteristic-zero hypotheses; the cotangent
complex itself is defined for arbitrary commutative ring maps.

Projectivity of a Lie module supports its enveloping CE resolution. Finite
projectivity, when needed for a Hom base-change isomorphism, is a separate
condition. Infinite cyclic totalizations retain their completion and derived-limit
requirements. Each theorem states the conditions needed for its own comparison.

Periodic cyclic homology uses the periodicity variable of a mixed complex,
together with the specified product and localization conventions.

## Related topics

- [Complexes and homology](../README.md)
- [Homotopy and derived categories](../../homotopy-and-derived-categories/README.md)
- [Resolutions and derived functors](../../resolutions-and-derived-functors/README.md)
- [Spectral sequences](../../spectral-sequences/README.md)
- [Algebras and differentials](../../../../RingTheory/algebras-and-differentials/README.md)

## Sources

- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge
  University Press, 1994.
- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University
  Press, 1956.
