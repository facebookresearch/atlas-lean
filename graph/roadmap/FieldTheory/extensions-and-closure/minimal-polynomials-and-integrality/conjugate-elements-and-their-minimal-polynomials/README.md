# Conjugate elements and their minimal polynomials

Equality of minimal polynomials is the starting point. Testing that equality at a root, realizing it by an automorphism, and writing the polynomial as a product over its distinct roots require different hypotheses. In particular, an orbit description for a normal extension does not by itself give a factorization without repeated roots.

## The relation and its root test

- [Conjugacy by equality of minimal polynomials](equality-of-minimal-polynomials.md)
- [Injective algebra maps preserve and reflect conjugacy](transport-by-an-injective-map.md)
- [Testing conjugacy by evaluating one minimal polynomial](integral-root-test.md)

## Automorphisms and distinct conjugates

- [Conjugacy and automorphism orbits in a normal extension](orbits-in-a-normal-extension.md)
- [When a separable element has a different conjugate in the same field](detecting-a-distinct-conjugate.md)

## The class, the root set and multiplicities

- [Classes of field elements with the same minimal polynomial](conjugacy-classes.md)
- [The roots in an algebraic extension are the elements of the conjugate class](class-as-a-root-set.md)
- [The multiset of roots in a separable extension](roots-counted-with-multiplicity.md)
- [Factoring the minimal polynomial over a conjugate class](product-over-a-conjugate-class.md)

## Related results

- [Separable extension](../../separable-extension.md)
- [Embeddings of a simple algebraic extension correspond to roots](https://github.com/facebookresearch/atlas-lean/blob/8f94662b10766b84c9a12c0654e7d66b98b6fe1e/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/embeddings-of-a-simple-algebraic-extension.md)
- [Extending a base-field isomorphism to splitting fields](https://github.com/facebookresearch/atlas-lean/blob/d56afed6ea4616d3caed3a19d61a23af82b51d0c/graph/roadmap/FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/extending-isomorphisms-to-splitting-fields.md)
- [Roots of the minimal polynomials suffice for a field embedding](https://github.com/facebookresearch/atlas-lean/blob/c11afde079f30b40899421443ee4f440e911b545/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/determination-of-extensions-by-their-minimal-pol/roots-give-an-embedding.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.14, p. 39 (Galois as defined in 3.9, p. 37), only for finite Galois extensions: the automorphism orbit, the distinct roots and their product.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the minimal-polynomial convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/Basic.lean#L32-L43), [the conjugacy predicate and automorphism/root criteria](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/IsConjRoot.lean), and [conjugate classes and their roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/ConjRootClass.lean), for the precise distinctions of generality made on the articles.
