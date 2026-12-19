# Irreducibility of Bessel polynomials with integer coefficient multipliers

Let $n\ge 1$ be an integer. For $0\le j\le n$, choose integers $a_j$ with $|a_0|=|a_n|=1$. Then the polynomial

$$F(X)=\sum_{j=0}^{n} a_j\,\frac{(n+j)!}{2^j\,j!\,(n-j)!}\,X^j$$

is irreducible in $\mathbb Q[X]$: it is not a product of two polynomials of positive degree over $\mathbb Q$. The signs of the endpoint multipliers are independent, and the interior multipliers may be zero. Choosing every $a_j=1$ gives the classical Bessel polynomial of degree $n$.

## Depends on

- [Explicit formula for the Bessel polynomials](bessel-polynomial-eq-sum.md), for the coefficients before multiplication by the integers $a_j$.
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here with coefficients in the rational field.
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md), applied to the multiplicative monoid of $\mathbb Q[X]$.

## Proof depends on

- Filaseta–Trifonov pass to $X^n F(2/X)$, which is irreducible exactly when $F$ is (author-hosted manuscript, §2, equation (1), pp. 1–2).
- Their factor-degree test uses slopes of the lower Newton polygon formed from the prime valuations of coefficients in reverse order. Lemma 1, recalled in §2, p. 2, excludes a range of factor degrees; Lemmas 2–4 apply this method to the factorial coefficients.
- [Legendre's formula with integer summands](../../../NumberTheory/distribution-of-primes/prime-gaps-short-intervals/breusch-s-theorem-on-primes-between-x-and-9x-8/part-07/legendre-sum9.md), for the floor-sum expression for $v_p(u!)$ used to bound the Newton-polygon slope in the proof of Lemma 4 (manuscript p. 4).
- In §3 (pp. 5–14), the authors assume there is a factor of degree $1\le k\le n/2$. Prime estimates and divisibility tests rule out such a $k$ in successive ranges, with the small degrees checked separately in Case 6.
- [Rightmost Newton polygon slope of a reversed Bessel polynomial](rightmost-newton-slope-of-reversed-bessel-polynomial.md)
- [Bessel factor-degree exclusion for nonnegative offsets](factor-degree-exclusion-for-nonnegative-offsets.md)
- [Bessel factor-degree exclusion for negative offsets](factor-degree-exclusion-for-negative-offsets.md)
- [A prime-divisor test for a prescribed Bessel factor degree](prime-divisor-test-for-a-prescribed-factor-degree.md)

## Expansion


The rightmost Newton polygon slope formula and three factor-degree tests describe the local obstructions for the scaled reversal. The remaining steps are to establish the reversal equivalence and the general Newton polygon obstruction for integer coefficient multipliers, then use the prime estimates and case analysis of §3 to exclude every degree $1\le k\le n/2$, including the finite check in Case 6.

## Related results

- [Evaluating a reversal at the inverse of a unit](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/evaluation-at-the-inverse.md)
- [Dumas irreducibility criterion](../../polynomials/irreducibility-criteria-for-integer-polynomials/irreducible-of-dumas-padic-criterion.md)

## Sources

- Michael Filaseta and Ognian Trifonov, [*The irreducibility of the Bessel polynomials*](https://doi.org/10.1515/crll.2002.069), *Journal für die reine und angewandte Mathematik* (Crelle) 550 (2002), 125–140. Locators refer to the [author-hosted manuscript](https://people.math.sc.edu/filaseta/papers/besselconj.pdf): §1, unnumbered theorem, p. 1; §2, equation (1) and Lemmas 1–4, pp. 1–5; §3, pp. 5–14.
