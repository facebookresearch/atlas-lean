# A dominant constant coefficient and a single integer value

Let $f(X)=\sum_{i=0}^n a_iX^i\in\mathbb Z[X]$ have degree $n\ge1$ and $a_0a_n\ne0$. Suppose $f(m)=pq$ for an integer $m$, a positive prime $p$ and a nonzero integer $q$. If

$$|a_0|>\sum_{i=1}^n |a_i|\,(|m|+|q|)^i,$$

then $f$ is irreducible in $\mathbb Q[X]$. Here there is no requirement that $|m|>|q|$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Undergraduate ring theory: a reading guide](../../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §8, for Gauss’s lemma applied to the primitive part. The nonzero content can be absorbed into one of the two positive-degree factors.
- [A small factor value when the product is a prime multiple](a-factor-value-dividing-the-cofactor.md)
- [Root distances on either side of a gap in moduli](distance-on-either-side-of-the-gap.md) using the outer inequality.
- [A lower bound for an integer polynomial evaluated away from its roots](evaluation-away-from-all-roots.md)
- Bonciocat–Bonciocat, proof of Proposition 1.4, p. 516: the triangle inequality excludes roots throughout the closed disk of radius $|m|+|q|$. The proof then uses the outer-root estimate from Lemma 1.1.

## Expansion

Formalize the outer-root estimate and its application in Bonciocat–Bonciocat, Proposition 1.4 (pp. 513, 516).

## Related results

- [Cohn's irreducibility criterion](../cohn-criterion.md)
- [A dominant leading coefficient and a single integer value](dominant-leading.md)
- [Counting Eisenstein polynomials of bounded height](https://github.com/facebookresearch/atlas-lean/blob/e54a956697d102793857e72f8b71c23ca72d82d9/graph/roadmap/Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/eisenstein-polynomials-of-bounded-height/README.md)

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://doi.org/10.4153/CMB-2009-052-9), *Canadian Mathematical Bulletin* 52 (2009), 511–520, Proposition 1.4, p. 513, and its proof, p. 516.
