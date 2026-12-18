# Irreducibility when no factor degree survives every prime

Let $f(X)=\sum_{j=0}^n a_jX^j\in\mathbb Z[X]$ have degree $n\ge 1$ and $a_0a_n\ne0$. Choose $k\ge2$ pairwise distinct primes $p_1,\ldots,p_k$.

For a chosen prime $p$, take the lower convex hull of the points $(j,v_p(a_j))$ for the nonzero coefficients. Here $v_p(a)$ is the exponent of $p$ in $a$; zero coefficients have valuation $+\infty$ and give no finite point. Read the lower edges from left to right, from abscissa $0$ to $n$. For each edge $E$, let $(u_E,v_E)$ be its displacement: $u_E>0$ is its horizontal width and $v_E$ is its signed change in height. Put

$$
g_E=\gcd(u_E,|v_E|),\qquad w_E=u_E/g_E.
$$

The edge contributes $g_E$ primitive lattice segments, each of width $w_E$. For this prime define

$$
S_p=\left\{\sum_E t_E w_E : t_E\in\{0,\ldots,g_E\}\right\}
       \cap\{1,\ldots,\lfloor n/2\rfloor\}.
$$

The sum runs over the edges at $p$. Widths of the same size still contribute with their full multiplicities. If $\bigcap_{i=1}^k S_{p_i}=\varnothing$, then $f$ is irreducible in $\mathbb Q[X]$. A nonempty intersection is not a certificate of reducibility.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb Z$ and $\mathbb Q$, for the coefficients, degree and factors of $f$.
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md) and [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md), for the primes and the coefficient valuations.
- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md), for the lower boundary; collinear coefficient points give one edge here. Bonciocat, §2 (v2, pp. 20–21), distinguishes a whole edge from the segments between consecutive lattice points on it.
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md), applied in the polynomial ring over $\mathbb Q$.

## Proof depends on

- [Undergraduate ring theory: a reading guide](../../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §8, for Gauss’s lemma: up to a constant, a factorization over $\mathbb Q$ gives an integer-polynomial factorization with the same factor degrees.
- Dumas’s product theorem, as recalled by Bonciocat (v2, pp. 21–22): the multiset of primitive segment vectors of a product combines the multisets from the factors. The horizontal components belonging to a factor therefore sum to its degree.

## Expansion

In a factorization with two positive degrees, the smaller degree lies between $1$ and $\lfloor n/2\rfloor$. Dumas’s theorem would put that same degree in every $S_{p_i}$. The primitive subdivision is essential: a factor may account for part of a whole edge.

## Related results

- [Dumas irreducibility criterion](../irreducible-of-dumas-padic-criterion.md) applies when a single prime gives a polygon consisting of one primitive segment.

## Sources

- N. C. Bonciocat, [*Schönemann–Eisenstein–Dumas-type irreducibility conditions that use arbitrarily many prime numbers*](https://doi.org/10.1080/00927872.2014.910800), *Communications in Algebra* **43** (2015), no. 8. Locators for [arXiv:1304.0874v2](https://arxiv.org/pdf/1304.0874v2): Theorem A′, p. 4; valuation convention, p. 2; proof of Theorem A and its explicit form A′, pp. 22–24.
