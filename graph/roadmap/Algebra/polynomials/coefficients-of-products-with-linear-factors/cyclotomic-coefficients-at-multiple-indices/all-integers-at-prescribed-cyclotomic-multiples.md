# Integer values of cyclotomic coefficients at prescribed multiples

For $N\ge1$, let $\Phi_N(X)\in\mathbb Z[X]$ be the ordinary cyclotomic polynomial, the product of $X-\zeta$ over the complex roots of unity of order exactly $N$. For $k\ge0$ put

$$
a(N,k)=[X^k]\Phi_N(X),\qquad c(N,k)=[X^k]\frac{1}{\Phi_N(X)}.
$$

The first coefficient is zero above the degree of the polynomial. In the second definition, $1/\Phi_N(X)$ is the inverse at zero in $\mathbb Z[[X]]$: multiplying this formal series by $\Phi_N(X)$ gives $1$. It is not the polynomial $(X^N-1)/\Phi_N(X)$.

Fix any positive integer $m$. Then

$$
\{a(mn,k): n\ge1,\ k\ge0\}=\mathbb Z,\qquad
\{c(mn,k): n\ge1,\ k\ge0\}=\mathbb Z,
$$

where $n$ and $k$ are integers. Each equality ranges over its own choices of multiplier and exponent: an integer occurring in the two sets need not be witnessed by the same pair.

## Depends on

- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) describes the order in $\mathbb C^\times$ that selects the roots defining $\Phi_N$.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives the coefficient function, specialized to $\mathbb Z$ for $a(N,k)$.
- For the inverse series in v1, p. 1, $\Phi_N$ has unit constant term; after dividing by that term, [Formal geometric series with zero constant coefficient](../../../../RingTheory/formal-power-series/majorants-convergence-and-coefficient-bounds/formal-geometric-series.md) gives the inverse of a series of the form $1-F$ with $F(0)=0$, using the discrete topology on $\mathbb Z$.
- [Ordinary and reciprocal cyclotomic coefficient sets](ordinary-and-reciprocal-coefficient-sets.md)

## Proof depends on

- Lemma 1 (v1, p. 2) gives integral values for $c(N,k)$ and makes them depend only on the residue of $k$ modulo $N$.
- Lemma 2 (v1, p. 2) shows that replacing a prescribed divisor $p^\ell d$ by $pd$ does not change either coefficient-value set, for a prime $p$ and positive integers $\ell,d$.
- Corollary 1 (v1, p. 2) reduces both sets to the product of the distinct prime divisors of $m$.
- Lemma 3 (v1, p. 3) uses the asymptotic prime count in a reduced residue class, as in the [Prime number theorem in arithmetic progressions](../../../../NumberTheory/distribution-of-primes/primes-in-progressions/prime-number-theorem-for-arithmetic-progressions/prime-number-theorem-arithmetic-progress.md) for modulus at least two.
- Corollary 2 (v1, p. 3) supplies any prescribed positive number of primes congruent to $1$ modulo $m$ in $(y,ry)$ for each fixed $r>1$ and every sufficiently large $y$.
- [Reciprocal cyclotomic coefficients are periodic](periodicity-of-the-reciprocal-coefficients.md)
- [Removing repeated primes from the prescribed multiple](removing-repeated-prime-factors-from-the-index.md)
- [Reduction to a squarefree prescribed multiple](squarefree-kernel-of-the-prescribed-multiple.md)
- [Primes congruent to one in multiplicative intervals](../../../../NumberTheory/distribution-of-primes/primes-in-progressions/prime-number-theorem-for-arithmetic-progressions/primes-one-modulo-a-fixed-integer-in-multiplicative-intervals.md)
- [A cyclotomic coefficient window from a cluster of primes](coefficient-window-from-a-cluster-of-primes.md)
- [Switching to reciprocal coefficients by prime parity](switching-to-a-reciprocal-by-prime-parity.md)

## Expansion

Formalize the two equalities of Theorem 1 with the index constrained to positive multiples of $m$, using polynomial coefficients in the first set and formal-series coefficients in the second.

## Sources

- Chun-Gang Ji, Wei-Ping Li and Pieter Moree, [*Values of coefficients of cyclotomic polynomials II*](https://doi.org/10.1016/j.disc.2008.02.011), *Discrete Mathematics* **309** (2009), no. 6, 1720–1723. Locators for [arXiv:0711.4898v1](https://arxiv.org/pdf/0711.4898v1): coefficient definitions and Theorem 1, p. 1; Lemmas 1–3 and Corollaries 1–2, pp. 2–3; proof, §3, pp. 3–4. The authors credit Suzuki for the unrestricted ordinary case, Ji and Li for the prime-power restriction in the ordinary case, and Moree for the unrestricted inverse-series case.
