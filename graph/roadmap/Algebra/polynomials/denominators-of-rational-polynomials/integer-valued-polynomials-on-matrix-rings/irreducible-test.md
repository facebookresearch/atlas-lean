# Restricting the matrix test to irreducible characteristic polynomials

Let $D$ be an integrally closed domain with fraction field $K$ and suppose its Jacobson radical is zero. For $n\ge1$ and $f\in K[X]$, membership in $\operatorname{Int}(M_n(D))$ can be tested using only the monic **irreducible** polynomials $p\in D[X]$ of degree $n$.

Precisely, membership is equivalent to requiring $\Phi^k f$ to be integral over $D$ on every submultiset of $k+1$ roots of any such $p$, for all $0\le k<n$. All the selected roots come from that same polynomial, in an algebraic closure of $K$, and their multiplicities are retained. The radical hypothesis is the additional assumption for this reduction; it is not part of the all-monic test.

## Depends on

- [Divided differences that test all matrices of a given size](all-matrices.md)
- [Units characterization of the Jacobson radical of a commutative ring](../../../../RingTheory/commutative-rings/jacobson-radical-unit-characterization.md), for the Jacobson radical as the intersection of the maximal ideals.
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Testing one matrix class on the root multiset](fixed-root-test.md)
- [Testing a family of characteristic polynomials modulo the denominator](family-test.md)
- [Units characterization of the Jacobson radical of a commutative ring](../../../../RingTheory/commutative-rings/jacobson-radical-unit-characterization.md), for the Jacobson radical as the intersection of the maximal ideals.

## Expansion

The extra input for Peruginelli, Theorem 4.1 (p. 566), is the irreducible-class intersection (5) under the zero-Jacobson-radical hypothesis, recalled in Remark 2.2 (p. 563).

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §4, Theorem 4.1, second assertion and proof, p. 566; §2, Remark 2.2, (4)–(5), p. 563, for the sufficient family recalled there.
