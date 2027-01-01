# A finite range for exceptions to four consecutive generators

Let $\mathbb F_q$ be a finite field of characteristic at least $5$. Suppose no $a\in\mathbb F_q$ makes $a,a+1,a+2,a+3$ four distinct generators of $\mathbb F_q^\times$, where each step adds the field unit and a generator is a nonzero element of order $q-1$. Then both bounds hold:

$$
q\le 3.29\times10^{32},\qquad \omega(q-1)\le23,
$$

where $\omega(q-1)$ counts the distinct prime divisors of $q-1$.

## Depends on

- [Finite fields](../../../finite-field-existence.md) and [order of an element](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) specify the field and the generator test.
- The [set of distinct prime factors](../../../../../RingTheory/factorization-domains/radicals-and-prime-factors-of-elements/distinct-normalized-primes.md) of $q-1$ has [cardinality](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md) $\omega(q-1)$.

## Proof depends on

- The [bound from the number of prime divisors](prime-factor-count-bound.md).
- The [prime-divisor sieve](prime-divisor-sieve.md).

## Sources

- Stephen D. Cohen, Tomás Oliveira e Silva and Tim Trudgian, *On consecutive primitive elements in a finite field*, *Bulletin of the London Mathematical Society* **47** (2015), 418–426. [arXiv:1410.6210v1](https://arxiv.org/abs/1410.6210v1), Theorem 2 and Table 1, row $n=4$, p. 2; comparison following Theorem 3, p. 4; Remark 1 and the construction of Table 1 in §4, p. 6.
- Tamiru Jarso and Tim Trudgian, *Four consecutive primitive elements in a finite field*, *Mathematics of Computation* **91** (2022), 1521–1532. [arXiv:2109.11691v1](https://arxiv.org/abs/2109.11691v1), §2.2, final paragraph, p. 4, for the two restrictions together.
