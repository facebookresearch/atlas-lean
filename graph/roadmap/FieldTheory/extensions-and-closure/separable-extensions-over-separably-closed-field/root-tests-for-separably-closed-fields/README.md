# Root tests for separably closed fields

A separably closed field need only split separable polynomials. One can recognize the field by testing a single root of each monic irreducible separable polynomial. The two power equations below illustrate why the image of the exponent in the field matters: a nonzero linear term plays a different role from a nonzero exponent.

## Recognizing the field

- [Separably closed field](splitting-separable-polynomials.md)
- [Testing separable closedness on monic irreducibles](testing-monic-irreducibles.md)

## Degrees and roots

- [An irreducible separable polynomial over a separably closed field is linear](degree-of-an-irreducible.md)
- [A separable polynomial has no roots exactly when it is constant](empty-root-multiset.md)

## Two power equations

- [Taking nth roots when the exponent is nonzero in the field](taking-nth-roots.md)
- [A root for a power term plus a nonzero linear term](a-power-term-and-a-linear-term.md)

## Separable extensions

- [The structure map of a separable extension of a separably closed field is bijective](separable-extensions-of-the-base.md)

## Related results

- [Separable extension](../../separable-extension.md)
- [Number of embeddings into a separably closed field](../alg-hom-card-eq-finrank-of-is-sep-closed.md)
- [Perfect field](https://github.com/facebookresearch/atlas-lean/blob/ef26e3023e306ae996d1c89067bd85e724ef0857/graph/roadmap/FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [Frobenius on the perfect closure is bijective](https://github.com/facebookresearch/atlas-lean/blob/5c28211b3eb3b2c30c5b0bf9f7d21ce0982f826f/graph/roadmap/FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/perfect-closures/frobenius-is-bijective.md)
- [Any separable contraction computes the same degree over a field](https://github.com/facebookresearch/atlas-lean/blob/2d5f169b836b7fd7de3ac4430fabd3105b99ae6f/graph/roadmap/FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/separable-degree-of-a-polynomial/degree-independent-of-contraction.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Definition 6.9(a), p. 91, for the splitting of nonconstant separable polynomials. The definition is not a construction of a separable closure.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [separable closedness, root criteria, power equations and separable extensions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsSepClosed.lean#L59-L211), and [separability via the formal derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L39-L50).
