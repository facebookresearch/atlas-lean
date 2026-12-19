# Terms with only small prime factors in a consecutive block

Let $n\ge2k\ge6$ be integers with $(n,k)\notin S\cup T$, where $S,T$ are the [exceptional blocks](exceptional-blocks-for-large-prime-divisors.md). Let $0\le f_1<\cdots<f_m<k$ be integers, $m\ge1$. Suppose every prime divisor of $\prod_{i=1}^m(n-f_i)$ is at most $k$.

Write $\pi(k)$ for the number of primes at most $k$. Set $\delta(k)=2$ for $3\le k\le6$, $\delta(k)=1$ for $7\le k\le16$ and $\delta(k)=0$ for $k\ge17$. Then

$$
m\le k-\left\lfloor\tfrac34\pi(k)\right\rfloor+1-\delta(k).
$$

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Exceptional blocks for large prime divisors](exceptional-blocks-for-large-prime-divisors.md)

## Proof depends on

- The small-length bound of Theorem A in Laishram and Shorey for $k\le18$.
- The prime-counting, Stirling and range bounds in their Lemmas 1–4 and the range exclusions in their Lemmas 5–8, for $k\ge19$.

## Expansion

Separate the estimates for the number of terms without a prime factor above the block length from the verification of the exceptional ranges in Theorem 2.C.

## Sources

- S. K. Khanduja, R. Khassa and S. Laishram, [*Some irreducibility results for truncated binomial expansions*](https://backend.univie.ac.at/fileadmin/user_upload/p_kgrc/Valuation_Theory/sud2011c.pdf), §2, Theorem 2.C and the definition of $\delta$, pp. 3–4, reporting the theorem of Laishram and Shorey (author manuscript; publication identified on p. 1). See also [arXiv:1306.0758v1](https://arxiv.org/pdf/1306.0758v1), same locators.
- S. Laishram and T. N. Shorey, [*Number of prime divisors in a product of consecutive integers*](https://www.impan.pl/shop/publication/transaction/download/product/83314), *Acta Arithmetica* **113** (2004), no. 4, Theorems A and 3, pp. 331–332, and Lemmas 1–8, pp. 333–340. The exceptional sets here use the list in Theorem 2.C above.
