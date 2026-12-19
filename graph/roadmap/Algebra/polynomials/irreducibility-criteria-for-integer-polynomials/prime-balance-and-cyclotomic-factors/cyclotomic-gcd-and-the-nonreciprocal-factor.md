# The cyclotomic gcd and the nonreciprocal factor of a prime-balanced polynomial

This is the primitive case of Koley–Reddy's Theorem 3. Write $f\in\mathbb Z[X]$ as

$$
f(X)=a_0+\sum_{i=1}^r a_iX^{n_i},\qquad 0<n_1<\cdots<n_r,
$$

where all the displayed coefficients are nonzero integers. Suppose $|a_0|=\sum_{i=1}^r |a_i|$ is prime and $f$ is primitive (its coefficients have gcd $1$).

**Koley–Reddy, Theorem 3 (primitive case).** If $f$ is reducible in $\mathbb Z[X]$, form the monic polynomial

$$
C(X)=\gcd_{1\le i\le r}\bigl(X^{n_i}+\operatorname{sgn}(a_0a_i)\bigr),
$$

where the sign is $1$ or $-1$ according to the sign of the indicated integer. Then $C$ is the product of all the monic cyclotomic factors of $f$, each with multiplicity one. The quotient $f/C$ is irreducible and, up to sign, is the unique nonreciprocal irreducible factor of $f$.

## Depends on

- The ambient ring is $\mathbb Z[X]$, as in [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md); the [Prime number](../../../../NumberTheory/primes-primality/prime-number.md) condition is on the positive integer $|a_0|$.
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md) applies to polynomial multiplication; the only units of $\mathbb Z[X]$ are $1$ and $-1$.

- For a [Primitive polynomial](../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/primitive-polynomial.md) over the integers, a nonunit constant cannot be a factor; [Gauss's lemma: a factorization over the field of fractions gives one over the ring](../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/gauss-lemma-factorization.md) relates positive-degree factors over $\mathbb Q$ to those over $\mathbb Z$.
- A [Reciprocal polynomial](../../../../NumberTheory/heights-mahler-measure/lehmer-s-mahler-measure-problem/is-reciprocal.md) of degree $d$ agrees up to sign with its reverse $X^df(1/X)$; nonreciprocal means that neither sign works.
- For $m\ge1$, the cyclotomic polynomial $\Phi_m$ is the [Modified cyclotomic polynomial over an integral domain](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial.md) with $R=\mathbb C$ and $n=m$. By [Irreducibility of the cyclotomic polynomials over the rationals](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-irreducible-over-rationals.md) it is the monic minimal polynomial over $\mathbb Q$ of each primitive $m$th root of unity. The gcd above is taken in $\mathbb Q[X]$ with leading coefficient one.

## Proof depends on

- The prime constant term singles out one irreducible factor with constant term of absolute value $|a_0|$; the coefficient balance excludes roots inside the unit disk, so the product of root moduli forces each other factor to be monic up to sign with every root on the unit circle, hence cyclotomic by Kronecker's theorem.
- At a root of unity $\zeta$, equality in the triangle inequality forces every term $a_i\zeta^{n_i}$ to have the direction of $-a_0$, giving $\zeta^{n_i}=-\operatorname{sgn}(a_0a_i)$ for every $i$; conversely those equations imply $f(\zeta)=0$.
- At a common zero of the signed binomials, $\zeta f'(\zeta)=-\operatorname{sgn}(a_0)\sum_i n_i|a_i|\ne0$, so no cyclotomic factor can occur twice.

## Expansion

Separate the argument identifying the unit-circle roots from the derivative argument that determines their multiplicities.

## Related results

- [Irreducibility when the middle term is linear](https://github.com/facebookresearch/atlas-lean/blob/2a799cb2b1ed9169e62a0864a186587a3c702a07/graph/roadmap/Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/factorization-of-integer-trinomials-with-prime-p/irreducibility-with-a-linear-middle-term.md) treats a different family with prime-power constant term and middle exponent one; it is not needed for the cyclotomic gcd formula.

## Sources

- Biswajit Koley and A. Satyanarayana Reddy, *An irreducibility criterion for polynomials over integers*, Bulletin Mathématique de la Société des Sciences Mathématiques de Roumanie, Nouvelle Série **63(111)** (2020), no. 1, 83–89, Zbl 1499.11322. Locators in [arXiv:1907.03307v1](https://arxiv.org/abs/1907.03307v1): coefficient and exponent conventions p. 1; Theorem 3 p. 2; proof, including equations (1)–(2) and the derivative argument, p. 3.
