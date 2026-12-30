# Finite verification of primitive triples after sieving

Let $q$ be an odd prime power outside

$$
\{3,5,7,9,13,25,29,61,81,121,169\}.
$$

Write $w$ for the number of distinct primes dividing $q-1$. Assume that $1\le w\le13$, that $q\le M_w$ for the [thirteen search bounds](primitive-triple-search-bounds.md), and that no positive divisor of $q-1$ passes the [numerical sieve test](primitive-triple-sieve-test.md).

Then some $g\in\mathbb F_q$ makes $g$, $g+1$ and $(g+1)+1$ nonzero elements of multiplicative order $q-1$. The same $g$ must work for all three positions, with addition in the field.

## Depends on

- [The search bounds](primitive-triple-search-bounds.md) specify $M_w$; [the sieve test](primitive-triple-sieve-test.md) specifies which orders remain to be checked.
- [Fields of prime-power order](../../finite-field-existence.md) and [multiplicative order](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md).

## Proof depends on

- [Reconstruction from prime powers](../../../../NumberTheory/primes-primality/divisibility-factorization/reconstruction-from-prime-power-factors/a-positive-natural-number-is-the-product-of-its.md), for the enumeration of $m=q-1$ in Algorithm 1.
- [Isomorphism over the prime field](../../nonempty-alg-equiv-of-card-eq.md), for passing from a concrete field model to any field of the same size.
- [The order criterion for powers](../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md), for checking the three orders in each field.

## Expansion

Separate coverage of the candidate list from verification of witnesses. For each $w$, certify that the enumeration includes every positive even $m<M_w$ with exactly $w$ distinct prime factors, including powers of two when $w=1$. Account for every discarded $m+1$ by the prime-power condition, the sieve test or the explicit exclusion list. For each remaining order, certify a starting element and all three orders in a field of that size. Include proper prime powers as well as primes.

## Sources

- Stephen D. Cohen, Tomás Oliveira e Silva and Tim Trudgian, [*On consecutive primitive elements in a finite field*](https://arxiv.org/pdf/1410.6210v1), *Bulletin of the London Mathematical Society* **47** (2015), 418–426. In arXiv:1410.6210v1, Theorem 1, p. 2; Theorem 5, p. 5; §5, p. 7, Algorithm 1, p. 8 and Table 2, p. 9. The authors report the finite computation in §5.
