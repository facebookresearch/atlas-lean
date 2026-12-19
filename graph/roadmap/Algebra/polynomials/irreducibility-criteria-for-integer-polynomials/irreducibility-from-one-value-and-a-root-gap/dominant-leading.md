# A dominant leading coefficient and a single integer value

Let $f(X)=\sum_{i=0}^n a_iX^i\in\mathbb Z[X]$ have degree $n\ge1$ and $a_0a_n\ne0$. Take nonzero integers $m,q$ and a positive prime $p$ such that $f(m)=pq$ and $|m|>|q|$. If

$$|a_n|>\sum_{i=0}^{n-1}|a_i|\,(|m|-|q|)^{i-n},$$

then $f$ is irreducible in $\mathbb Q[X]$. The base of the negative powers is positive by the strict hypothesis on $|m|$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Undergraduate ring theory: a reading guide](../../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §8, for Gauss’s lemma applied to the primitive part. The nonzero content can be absorbed into one of the two positive-degree factors.
- [A small factor value when the product is a prime multiple](a-factor-value-dividing-the-cofactor.md)
- [Root distances on either side of a gap in moduli](distance-on-either-side-of-the-gap.md) using the inner inequality.
- [A lower bound for an integer polynomial evaluated away from its roots](evaluation-away-from-all-roots.md)
- The proof of Proposition 1.5 on p. 516 divides the root equation by the highest power of the root and uses the triangle inequality to exclude roots of modulus at least $|m|-|q|$.

## Expansion

Formalize the inner-root estimate in Bonciocat–Bonciocat, Proposition 1.5 (pp. 513, 516).

## Related results

- [A dominant constant coefficient and a single integer value](dominant-constant.md)
- [Root bound by the L1 norm](../../../zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/aeval-lt-l1-norm-of-monic-of-aeval-eq-ze.md)

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://doi.org/10.4153/CMB-2009-052-9), *Canadian Mathematical Bulletin* 52 (2009), 511–520, Proposition 1.5, p. 513, and its proof, p. 516.
