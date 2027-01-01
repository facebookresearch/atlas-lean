# A prime-divisor sieve for consecutive primitive elements

Let $\mathbb F_q$ be a finite field of characteristic $p$. Choose an integer $n$ with $3\le n\le p$ and a positive divisor $e$ of $q-1$. Let $\omega$ count the distinct primes dividing $q-1$, and let $P$ be the set of those primes that do not divide $e$. Set

$$
s=|P|,\qquad \delta=1-n\sum_{\ell\in P}\frac1\ell.
$$

Use real arithmetic in the inequality, including the subtraction $ns-1$. If $P$ is empty, use $s=0$ and $\delta=1$. Assume $\delta>0$ and

$$
q>\left((n-1)\left(\frac{ns-1}{\delta}+2\right)2^{n(\omega-s)}\right)^2.
$$

Then there is an $a\in\mathbb F_q$ such that $a,a+1,\ldots,a+n-1$ are distinct generators of $\mathbb F_q^\times$. Here $1$ is the field unit, and a generator is a nonzero element of order $q-1$.

## Depends on

- [Finite fields](../../../finite-field-existence.md) and [order of an element](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) give the domain and the order condition.
- The [sets of distinct prime factors](../../../../../RingTheory/factorization-domains/radicals-and-prime-factors-of-elements/distinct-normalized-primes.md) of $q-1$ and $e$ determine $P$; $s$ and $\omega$ are [finite cardinalities](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md).

## Proof depends on

- The [counting sieve](counting-sieve.md) of Cohen, Oliveira e Silva and Trudgian, Lemma 5.
- The [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md) and [Euler's totient](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md) in equation (2) and Lemma 1.
- The [character-sum estimate](character-sums-over-consecutive-translates.md) and the count estimates in Lemmas 3 and 4.

## Sources

- Tamiru Jarso and Tim Trudgian, *Four consecutive primitive elements in a finite field*, *Mathematics of Computation* **91** (2022), 1521–1532. [arXiv:2109.11691v1](https://arxiv.org/abs/2109.11691v1), pp. 1–2 for generators and $\omega$; §2.2, p. 4, Lemma 2.1, inequality (2.1).
- Stephen D. Cohen, Tomás Oliveira e Silva and Tim Trudgian, *On consecutive primitive elements in a finite field*, *Bulletin of the London Mathematical Society* **47** (2015), 418–426. [arXiv:1410.6210v1](https://arxiv.org/abs/1410.6210v1), §§2–3, pp. 2–6: equation (2), Lemmas 1–5 and Theorem 5, inequality (6) and its proof.
