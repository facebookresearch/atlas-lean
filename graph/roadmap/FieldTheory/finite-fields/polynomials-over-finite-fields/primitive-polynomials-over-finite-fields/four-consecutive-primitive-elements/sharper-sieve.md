# A sharper sieve for field sizes congruent to three modulo four

Let $\mathbb F_q$ have characteristic $p$ and suppose $q\equiv3\pmod4$. Fix an integer $3\le n\le p$ and an **even** positive divisor $e$ of $q-1$. Write $\omega$ for the number of distinct prime divisors of $q-1$. Among these primes, collect those not dividing $e$ in a set $P$. Put

$$
s=|P|,\qquad \delta=1-n\sum_{\ell\in P}\frac1\ell,
$$

so that $s=0$ and $\delta=1$ when $P$ is empty. Use real arithmetic in the inequality, including the subtraction $ns-1$. If $\delta>0$ and

$$
q>\left(\frac{n-1}{2}\left(\frac{ns-1}{\delta}+2\right)2^{n(\omega-s)}\right)^2,
$$

then for some $a\in\mathbb F_q$ the $n$ elements $a,a+1,\ldots,a+n-1$ are distinct and each generates $\mathbb F_q^\times$. The increments add the field unit; the required elements are nonzero and have order $q-1$.

## Depends on

- [Finite fields](../../../finite-field-existence.md) and [order of an element](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) give the field and the generator condition.
- The [sets of distinct prime factors](../../../../../RingTheory/factorization-domains/radicals-and-prime-factors-of-elements/distinct-normalized-primes.md) of $q-1$ and $e$ determine $P$; $s$ and $\omega$ are [finite cardinalities](../../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md).

## Proof depends on

- The [counting sieve](counting-sieve.md) of Cohen, Oliveira e Silva and Trudgian, Lemma 5.
- The [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md) and [Euler's totient](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md) in equation (2) and Lemma 1.
- The [character-sum estimate](character-sums-over-consecutive-translates.md) and the reversal symmetry used to prove Theorems 4 and 6.

## Sources

- Tamiru Jarso and Tim Trudgian, *Four consecutive primitive elements in a finite field*, *Mathematics of Computation* **91** (2022), 1521–1532. [arXiv:2109.11691v1](https://arxiv.org/abs/2109.11691v1), pp. 1–2 for generators and $\omega$; §2.2, p. 4, Lemma 2.2, inequality (2.2).
- Stephen D. Cohen, Tomás Oliveira e Silva and Tim Trudgian, *On consecutive primitive elements in a finite field*, *Bulletin of the London Mathematical Society* **47** (2015), 418–426. [arXiv:1410.6210v1](https://arxiv.org/abs/1410.6210v1), §2, pp. 2–4, equation (2), Lemmas 1–3 and the reversal argument for Theorem 4; §3, pp. 5–6, Lemmas 4–5 and Theorem 6. Theorem 6 explicitly assumes $q\ge7$; the statement above follows Jarso and Trudgian's Lemma 2.2.
