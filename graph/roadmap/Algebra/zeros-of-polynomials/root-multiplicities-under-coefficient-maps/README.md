# Root multiplicities under coefficient maps

Changing coefficients can merge distinct roots, or make new roots appear outside the image of the coefficient ring. The multiplicity of one point, the total contribution from points mapping to it, and the full multiset of target roots answer different questions.

## One point at a time

- [A coefficient map cannot decrease multiplicity if the image polynomial is nonzero](multiplicity-cannot-decrease.md)
- [An injective coefficient map preserves multiplicity at each original point](multiplicity-under-an-injection.md)

## When several roots have the same image

- [The total count of roots with a common image bounds its multiplicity](counting-colliding-roots.md)
- [Mapped roots are contained in the target root multiset](inclusion-of-multisets.md)

## Two exact multiset comparisons

- [Filtering roots to the image recovers the original root multiset](filtering-to-the-image.md)
- [A full source root count gives equality after mapping coefficients](when-the-multisets-agree.md)

## Related results

- [A polynomial over an integral domain has at most as many roots as its degree](../card-roots-le-degree.md)
- [Root count with multiplicity detects splitting](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/counting-roots.md)
- [Root multiplicity under a regular scaling factor](https://github.com/facebookresearch/atlas-lean/blob/42d3a83a03ea5ab76f2c75c201d9e9361fb96505/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/scaling-the-roots-of-a-polynomial/multiplicity.md)
- [A polynomial lifts exactly when all its coefficients lift](https://github.com/facebookresearch/atlas-lean/blob/8b4c46a72a457d532c7a17181a2b45a8b9f0c567/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/lifting-polynomials-through-coefficient-maps/coefficient-test.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), p. 31, equation (4) and the following discussion, for the field case of transporting a split factorization with its multiplicities. This does not cover collisions under noninjective ring maps.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [multiplicities and multisets under coefficient homomorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L929-L1033).
