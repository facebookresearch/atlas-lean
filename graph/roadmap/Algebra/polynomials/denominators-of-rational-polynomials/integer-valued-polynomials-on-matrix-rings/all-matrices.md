# Divided differences that test all matrices of a given size

Let $D$ be an integrally closed domain with fraction field $K$, fix an algebraic closure of $K$, take $n\ge1$ and $f\in K[X]$. Then $f\in\operatorname{Int}(M_n(D))$ if and only if the following test always succeeds:

For each monic $p\in D[X]$ of degree $n$, for every $k$ with $0\le k<n$, choose any $k+1$ entries from the multiset of roots of $p$ and evaluate the order-$k$ divided difference of $f$ at those entries. Its value must be integral over $D$.

The nodes are chosen together from **one** $p$, with each root available as often as its multiplicity permits. They are not arbitrary independent choices of integral elements of degree at most $n$. The test requires integrality over $D$, not that every divided difference lie in $D$ itself.

## Depends on

- [Scalar polynomials taking integral matrix values](matrix-values.md)
- [Matrices with prescribed characteristic polynomial](prescribed-polynomial.md)
- [Divided differences as formal polynomial quotients](formal-divided-difference.md)
- [Symmetry of polynomial divided differences](divided-difference-symmetry.md)
- [Reading route: core graduate commutative algebra](../../../../RingTheory/ideals-and-constructions/core-commutative-algebra-reading-route.md), §6, for an integrally closed domain inside its fraction field.
- [The elements integral over a commutative ring form a subalgebra](../../../../RingTheory/integral-extensions/algebraic-integers-ring.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)

## Proof depends on

- [Testing a family of characteristic polynomials modulo the denominator](family-test.md)
- [Testing one matrix class on the root multiset](fixed-root-test.md)

## Expansion

Combine the fixed-root-multiset criterion over all monic degree-$n$ characteristic polynomials, as in Peruginelli, Theorem 4.1, p. 566.

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §4, Theorem 4.1, first assertion, p. 566; Remark 4.2, pp. 566–567, for the restriction on the nodes.
