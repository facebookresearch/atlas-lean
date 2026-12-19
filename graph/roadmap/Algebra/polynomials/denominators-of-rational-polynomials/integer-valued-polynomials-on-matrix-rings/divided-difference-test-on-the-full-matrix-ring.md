# Divided differences that test all matrices of a given size

Let $D$ be an integrally closed domain with fraction field $K$, fix an algebraic closure of $K$, take $n\ge1$ and $f\in K[X]$. Then $f\in\operatorname{Int}(M_n(D))$ if and only if the following test always succeeds:

For each monic $p\in D[X]$ of degree $n$, for every $k$ with $0\le k<n$, choose any $k+1$ entries from the multiset of roots of $p$ and evaluate the order-$k$ divided difference of $f$ at those entries. Its value must be integral over $D$.

The nodes are chosen together from **one** $p$, with each root available as often as its multiplicity permits. They are not arbitrary independent choices of integral elements of degree at most $n$. The test requires integrality over $D$, not that every divided difference lie in $D$ itself.

## Depends on

- [Scalar polynomials taking integral matrix values](matrix-values.md)
- [Matrices with prescribed characteristic polynomial](prescribed-polynomial.md)
- [Polynomial divided differences at possibly repeated nodes](polynomial-differences.md)
- [Normal domain](../../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md)
- [The elements integral over a commutative ring form a subalgebra](../../../../RingTheory/integral-extensions/algebraic-integers-ring.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)

## Proof depends on

- [Testing a family of characteristic polynomials modulo the denominator](family-test.md), for the full family of monic polynomials.
- [Testing one matrix class on the root multiset](fixed-root-test.md), for each individual characteristic polynomial.
- [Monicity of the characteristic polynomial of a matrix](monicity-of-the-matrix-characteristic-polynomial.md)
- [Degree of the characteristic polynomial of a matrix](degree-of-the-matrix-characteristic-polynomial.md)
- [A preimage as a union of fibers](union-of-selected-fibers.md), for the union of the characteristic classes.
- [Testing a predicate on a union](testing-on-a-union.md), for testing the matrix-value condition on each class.
- [A denominator for a polynomial over a localization](a-denominator-for-a-polynomial-over-a-localization.md), for a common denominator of the coefficients.
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Every polynomial over a field has a splitting field](../../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [Counting roots after extending coefficients to an algebraically closed field](root-count-over-an-algebraically-closed-algebra.md), to count root occurrences rather than distinct roots.
- [A splitting field inside a given extension](splitting-subfield-generated-by-the-roots.md), for a splitting field inside the chosen closure.
- [Transport of the roots of a split polynomial](transport-of-a-split-root-multiset.md)
- [Submultisets under an injection](submultisets-under-an-injection.md), for the multiplicity constraint on the selected nodes.
- [Multivariate evaluation through an algebra map](multivariate-evaluation-through-an-algebra-map.md), for the divided difference as a polynomial in its nodes.
- [Integrality under an injective algebra homomorphism](integrality-reflected-by-an-algebra-embedding.md), to compare the tests in the two fields.

## Expansion

Identify the test on all matrices with the intersection of the tests on the characteristic classes, as in (3). Apply the fixed-class criterion with one denominator for the coefficients of $f$. For each $p$, compare the divided differences in its splitting field with those in the chosen algebraic closure. Track the selected occurrences of roots of that same $p$, including repeated values.

## Sources

- Giulio Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://arxiv.org/pdf/1301.6332v3), arXiv:1301.6332v3 (9 June 2013), §2, Definition 2.1, pp. 2–3, and Remark 2.2, (3), p. 4 (the characteristic classes and their intersection of tests); §4, Proposition 4.1 and Remark 4.1, p. 7 (the test in a splitting field); Theorem 4.1, first assertion and proof, and Remark 4.2, p. 8 (all matrices and the restriction to a single polynomial).
- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §4, Theorem 4.1, first assertion, p. 566 (not read; unverified); Remark 4.2, pp. 566–567 (not read; unverified).
