# Search bounds for three consecutive primitive elements

Let $q$ be an odd prime power and let $w=\omega(q-1)$ count the distinct prime divisors of $q-1$. Suppose **no** positive divisor of $q-1$ passes the [numerical sieve test for three translates](primitive-triple-sieve-test.md). Then $1\le w\le13$ and $q\le M_w$, with the bounds indexed from one as follows:

$$
\begin{aligned}
M_1 &= 256, & M_2 &= 16\,384, \\
M_3 &= 802\,816, & M_4 &= 31\,719\,424, \\
M_5 &= 368\,212\,715, & M_6 &= 9\,777\,432\,663, \\
M_7 &= 48\,913\,046\,416, & M_8 &= 327\,363\,505\,978, \\
M_9 &= 6\,245\,429\,709\,655, & M_{10} &= 22\,053\,999\,260\,750, \\
M_{11} &= 117\,121\,857\,096\,884, & M_{12} &= 1\,307\,042\,588\,523\,590, \\
M_{13} &= 3\,489\,135\,957\,826\,319.
\end{aligned}
$$

## Depends on

- [The numerical sieve test](primitive-triple-sieve-test.md), for the two strict inequalities and the convention for $\omega$.

## Proof depends on

- [Prime-power factorization](../../../../NumberTheory/primes-primality/divisibility-factorization/reconstruction-from-prime-power-factors/a-positive-natural-number-is-the-product-of-its.md) and [the product of the first $w$ primes](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/gcd-sums-and-unitary-divisors/gaps-between-reduced-residues/first-primes-product.md), for the lower bound on $q-1$ at fixed $w$.
- [The primorial bound for $w\ge50$](primitive-triple-primorial-bound.md).
- The finite comparisons in §§4–5: the eight largest prime factors for $14\le w\le49$, and the bounds in the second column of Table 2 for $1\le w\le13$. Remark 1 specifies the choice of primes for a fixed number of omitted factors.

## Sources

- Stephen D. Cohen, Tomás Oliveira e Silva and Tim Trudgian, [*On consecutive primitive elements in a finite field*](https://arxiv.org/pdf/1410.6210v1), *Bulletin of the London Mathematical Society* **47** (2015), 418–426. In arXiv:1410.6210v1, application after Theorem 3, p. 4; Theorem 5, equation (6), p. 5; Remark 1 and §4, p. 6; §5, p. 7 and Table 2, p. 9, column headed by $M$.
