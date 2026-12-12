# A prime value test for polynomials with coefficients all plus or minus one

Let $f(X)=\sum_{i=0}^n a_iX^i$ be a nonconstant polynomial with $a_i\in\{-1,1\}$ for every $0\le i\le n$. If $m$ is an integer with $|m|\ge3$ and $f(m)$ is a positive prime, then $f$ is irreducible in $\mathbb Q[X]$. The bound on $|m|$ includes equality, and the coefficient condition includes every power from zero through $n$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [A dominant leading coefficient and a single integer value](dominant-leading.md)
- Bonciocat–Bonciocat, pp. 513–514, deduce Corollary 1.7 from Proposition 1.5; for a prime value the cofactor is one and the sum in that proposition is a finite geometric sum.

## Expansion

Specialize the leading-coefficient test as in Bonciocat–Bonciocat, Corollary 1.7 (p. 514).

## Related results

- [Cohn's irreducibility criterion](../cohn-criterion.md)
- [An irreducibility test using common complex roots with the mirror](https://github.com/facebookresearch/atlas-lean/blob/af5d156aa1cf126de7ea74a835d8e329040c4051/graph/roadmap/Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/irreducibility-of-unit-trinomials/common-complex-roots.md)

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://doi.org/10.4153/CMB-2009-052-9), *Canadian Mathematical Bulletin* 52 (2009), 511–520, Proposition 1.5 and the sentence after it, p. 513; Corollary 1.7, p. 514.
