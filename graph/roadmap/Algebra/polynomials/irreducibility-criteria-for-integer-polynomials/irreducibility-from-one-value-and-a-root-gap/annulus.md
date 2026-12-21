# An annulus without roots gives an irreducibility test

Let $f\in\mathbb Z[X]$ have positive degree. Choose an integer $m$, a positive prime $p$ and a nonzero integer $q$ such that $f(m)=pq$. Suppose there are positive real numbers $A,B$ with

$$A<|m|-|q|<|m|+|q|<B.$$

If $f$ has no complex root $z$ with $A<|z|<B$, then $f$ is irreducible in $\mathbb Q[X]$. The annulus is open: the root-exclusion hypothesis does not forbid roots on its boundary circles.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Prime elements in a commutative monoid with zero](../../../divisibility-and-gcd/prime-elements.md)
- Bonciocat–Bonciocat, proof of Lemma 1.1, p. 515: a factorization into positive-degree integer polynomials gives a factor whose value at $m$ divides $q$. Factoring that polynomial over $\mathbb C$ and using the distances of its roots from $m$ gives the incompatible lower bound in (1).

## Expansion

Formalize the factor-value contradiction in Bonciocat–Bonciocat, Lemma 1.1 (pp. 512, 515).

## Related results

- [Cohn's irreducibility criterion](../cohn-criterion.md)
- [An irreducibility test using common complex roots with the mirror](https://github.com/facebookresearch/atlas-lean/blob/af5d156aa1cf126de7ea74a835d8e329040c4051/graph/roadmap/Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/irreducibility-of-unit-trinomials/common-complex-roots.md)

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://doi.org/10.4153/CMB-2009-052-9), *Canadian Mathematical Bulletin* 52 (2009), 511–520, Lemma 1.1, p. 512, and its proof, p. 515.
