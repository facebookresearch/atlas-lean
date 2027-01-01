# Every field order extends across a finite extension of odd degree

Let $K\subseteq L$ be fields such that the dimension $[L:K]$ of $L$ as a $K$-vector space is a finite odd integer. For every field order on $K$ there exists a field order on $L$ whose restriction to $K$ is that order.

In terms of nonnegative cones, for each order cone $P$ on $K$ one can find an order cone $Q$ on $L$ with $Q\cap K=P$. The assertion is existence for each specified order, not uniqueness of $Q$. It includes degree one and does not assume that the extension is normal.

## Depends on

- [Field](../../field.md)
- [Subfield](../../subfield.md), for the inclusion of the base in the extension.
- [Maximal proper preorderings of a field](../field-orders-from-maximal-preorderings.md), for the nonnegative cone of a field order.
- [An ordered field](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/ordered-field.md), for the notion of a field order.
- [Subfields inherit the strict order of the ambient field](../../../ordered-algebraic-structures/ordered-rings-and-fields/ordered-fields-and-semifields/subfields-inherit-the-strict-order-of-the-ambien/statement.md), for the restriction to $K$ of a field order on $L$.
- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md), applied to $L$ over $K$.
- [Any two bases are indexed by sets of the same cardinality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md), for independence of the dimension from the chosen basis.

## Proof depends on

- [Extending a prescribed order to a field extension](../order-extension-to-a-field.md), for turning failure of extension into a weighted-square representation of $-1$.
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [The order embedding of the rationals into a linearly ordered field](../../../../SetTheory/number-systems/the-canonical-ring-homomorphism-from-the-rationa/the-order-embedding-of-the-rationals-into-a-line.md), for characteristic zero of an ordered field.
- [A finite extension is algebraic and finitely generated](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/finite-extension-algebraic-and-finitely-generated.md), for the algebraicity of $L$ over $K$.
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md), for the definition of separability.
- [Separability of irreducibles in characteristic zero](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/irreducibles-in-characteristic-zero.md), applied to minimal polynomials: an algebraic extension of a field of characteristic zero is separable.
- [Minimal polynomial of an algebraic element](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/minimal-polynomial.md), for the minimal polynomial $f$ of the primitive element.
- [Irreducibility of the minimal polynomial of an algebraic element](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/minimal-polynomial-irreducible.md)
- [The degree of a simple algebraic extension is the degree of the minimal polynomial](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-simple-algebraic-extension.md), so that $\deg f=[L:K]$ is odd.
- [Powers of the generator form a basis of a simple algebraic extension](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/power-basis-of-a-simple-algebraic-extension.md), for writing elements of $L$ as polynomials of degree less than $\deg f$ in the primitive element.
- [The minimal polynomial divides every polynomial vanishing at the element](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/minimal-polynomial-divides-annihilators.md)
- [Primitive element theorem for finite separable field extensions](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/primitive-element-theorem.md), for a single generator of the extension.
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for polynomial representatives of elements of the simple extension, and for the coefficients of sums and products.
- [Degree from the largest exponent](../../../polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md), for the highest terms.
- [Natural degree of a product](../../../polynomials/univariate-polynomial-arithmetic/natural-degree-of-a-product/statement.md)
- [Sums of squares in an ordered semiring are nonnegative](../nonnegative.md), for the sign of the ordered-field square coefficients in the leading terms.
- [A polynomial of odd degree has an irreducible factor of odd degree](../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/odd-degree-irreducible-factor.md)
- [Every polynomial over a field has a splitting field](../../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md), for a root of the smaller odd-degree irreducible factor.
- [Subfield generated by a subset over a base field](../../../../FieldTheory/extensions-and-closure/generated-subfield.md), for the subfield generated by that root.
- [Monic irreducible annihilators are minimal polynomials](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/monic-irreducible-annihilators.md), for the degree of that subfield.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, Theorem 1.3.6 and proof, printed p. 11. Definition 1.3.1 and Theorem 1.3.2, p. 10, specify the restriction condition and the obstruction used in the proof.
