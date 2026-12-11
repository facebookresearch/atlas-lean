# Separable degree of a polynomial

If a polynomial has the form $g(X^{p^m})$ with $g$ separable, two numbers enter the picture: the degree of $g$ and the factor $p^m$ coming from the exponents. This section separates the arithmetic of those degrees from the question of when the degree of $g$ is intrinsic. The first four articles allow an arbitrary commutative semiring and use an explicit substitution parameter. The last two use the characteristic of a field to compare different contractions.

## The contraction and the two degrees

- [A separable contraction reverses an exponent substitution](separable-contraction.md)
- [Defining the separable degree using a chosen contraction](degree-of-a-chosen-contraction.md)
- [The degree before and after an exponent substitution](degree-before-and-after-expansion.md)
- [At parameter one the separable degree is the original degree](parameter-one.md)

## Why the choice does not affect the degree over a field

- [Equal expansions of separable polynomials have equal contraction degrees](comparing-two-expansions.md)
- [Any separable contraction computes the same degree over a field](degree-independent-of-contraction.md)

## Related results

- [Irreducible polynomials are expansions of separable irreducibles](../exists-irreducible-separable-expand-eq.md)
- [The separable irreducible underlying an irreducible polynomial is unique](../unique-irreducible-separable-expand-eq.md)
- [Irreducible polynomials are uniquely expansions of separable irreducibles](../exists-unique-irreducible-separable-expa.md)
- [Derivative test for an irreducible polynomial](https://github.com/facebookresearch/atlas-lean/blob/ef26e3023e306ae996d1c89067bd85e724ef0857/graph/roadmap/FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/inseparable-irreducible-and-zero-derivative.md)

## Sources

- K. Conrad, [*Separability*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf), PDF of 21 March 2025, Theorem A.1 and its proof, p. 10, on a maximal exponent substitution for an irreducible polynomial in positive characteristic.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Proposition 2.20, p. 32, and Definition 2.22 with the paragraph following it, p. 33, on detecting inseparable irreducibles by the exponents in positive characteristic.
