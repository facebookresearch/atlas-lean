# A bound from the number of prime divisors for consecutive generators

Let $\mathbb F_q$ be a finite field of characteristic $p$ and let $3\le n\le p$ be an integer. Write $\omega(q-1)$ for the number of distinct primes dividing $q-1$. If

$$
q\ge (n-1)^2\,2^{2n\omega(q-1)},
$$

then some $a\in\mathbb F_q$ gives $n$ distinct nonzero elements $a,a+1,\ldots,a+n-1$, each of multiplicative order $q-1$. Each step adds the field unit.

## Depends on

- [Finite fields](../../../finite-field-existence.md) and [multiplicative order](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) specify the field and the generator condition.
- The [distinct prime factors](../../../../../RingTheory/factorization-domains/radicals-and-prime-factors-of-elements/distinct-normalized-primes.md) of $q-1$ form the set whose [cardinality](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md) is $\omega(q-1)$.

## Proof depends on

- The [cyclic multiplicative group](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md) is the group in which the proof tests for generators.
- The [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md) and [Euler's totient](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md) in equation (2) and Lemma 1.
- The [estimate for character sums over consecutive translates](character-sums-over-consecutive-translates.md) and the count bound in Lemma 3.

## Sources

- Stephen D. Cohen, Tomás Oliveira e Silva and Tim Trudgian, *On consecutive primitive elements in a finite field*, *Bulletin of the London Mathematical Society* **47** (2015), 418–426. [arXiv:1410.6210v1](https://arxiv.org/abs/1410.6210v1), §2, pp. 2–4: equation (2), Lemmas 1–3 and Theorem 3, inequality (3).
