# A common divisor of all factor degrees

Fix $f(X)=\sum_{j=0}^n a_jX^j\in\mathbb Z[X]$ with $n\ge1$ and $a_0a_n\ne0$, and let $p_1,\ldots,p_k$ be distinct primes with $k\ge2$. For each such $p$, form the lower Newton polygon of the points $(j,v_p(a_j))$ with $a_j\ne0$. Orient each edge $E$ from smaller to larger abscissa. If its displacement is $(u_E,v_E)$, set $g_E=\gcd(u_E,|v_E|)$; this edge gives $g_E$ copies of the primitive width $w_E=u_E/g_E$. Let

$$
d_p=\gcd_E w_E.
$$

It is the gcd of the primitive widths, not the gcd of the undivided edge widths. Each $d_p$ divides $n$, since all the primitive widths at $p$, with their multiplicities, sum to $n$.

For every factor $h$ of $f$ in $\mathbb Q[X]$,

$$
\frac{n}{\gcd(n/d_{p_1},\ldots,n/d_{p_k})}\ \mid\ \deg h.
$$

In particular, $\gcd(n/d_{p_1},\ldots,n/d_{p_k})=1$ is sufficient for irreducibility over $\mathbb Q$. The displayed divisor restricts the possible degrees; being a multiple of it does not ensure that a factor exists.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb Z$ and $\mathbb Q$, for the coefficients, degree and factors of $f$.
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md) and [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md), for the primes and the coefficient valuations.
- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md), for the lower Newton polygon; collinear coefficient points, including the case of only two points, give one edge here.
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md), applied to $\mathbb Q[X]$.

## Proof depends on

- Dumas’s product theorem, recalled in Bonciocat (v2, p. 22), and [Undergraduate ring theory: a reading guide](../../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §8, for Gauss’s lemma. For each prime, a factor degree is a sum of primitive widths and hence is divisible by their gcd.
- Bonciocat, proof of Theorem B, equation (1) (v2, p. 24): for divisors $d_1,\ldots,d_k$ of $n$, their least common multiple equals $n/\gcd(n/d_1,\ldots,n/d_k)$. Bonciocat refers to Mott’s Lemma 3.11 for this identity.

## Expansion

Take the least common multiple of the per-prime divisors. When it equals $n$, a nonconstant factor must have the full degree, so no factorization into two positive-degree polynomials is possible.

## Related results

- [Irreducibility when no factor degree survives every prime](disjoint-sets-of-factor-degrees.md) uses the same primitive widths with multiplicity; its empty-intersection hypothesis is not required here.

## Sources

- N. C. Bonciocat, [*Schönemann–Eisenstein–Dumas-type irreducibility conditions that use arbitrarily many prime numbers*](https://doi.org/10.1080/00927872.2014.910800), *Communications in Algebra* **43** (2015), no. 8. Locators for [arXiv:1304.0874v2](https://arxiv.org/pdf/1304.0874v2): Theorem B′, p. 4; the divisibility argument for Theorem B on p. 24 and its conversion to the edge formula in the proof of B′ on p. 25.
