# A dominant leading coefficient and a single integer value

Let $f(X)=\sum_{i=0}^n a_iX^i\in\mathbb Z[X]$ have degree $n\ge1$ and $a_0a_n\ne0$. Take nonzero integers $m,q$ and a positive prime $p$ such that $f(m)=pq$ and $|m|>|q|$. If

$$|a_n|>\sum_{i=0}^{n-1}|a_i|\,(|m|-|q|)^{i-n},$$

then $f$ is irreducible in $\mathbb Q[X]$. The base of the negative powers is positive by the strict hypothesis on $|m|$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [An annulus without roots gives an irreducibility test](annulus.md), for the factor-value estimate when all the roots lie on the inner side.
- The proof of Proposition 1.5 on p. 516 divides the root equation by the highest power of the root and uses the triangle inequality to exclude roots of modulus at least $|m|-|q|$.

## Expansion

Formalize the inner-root estimate in Bonciocat–Bonciocat, Proposition 1.5 (pp. 513, 516).

## Related results

- [A dominant constant coefficient and a single integer value](dominant-constant.md)
- [Root bound by the L1 norm](../../../zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/aeval-lt-l1-norm-of-monic-of-aeval-eq-ze.md)

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://doi.org/10.4153/CMB-2009-052-9), *Canadian Mathematical Bulletin* 52 (2009), 511–520, Proposition 1.5, p. 513, and its proof, p. 516.
