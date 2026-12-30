# A sieve criterion for three consecutive primitive elements

Let $q$ be an odd prime power. Suppose some positive divisor $e$ of $q-1$ passes the [numerical sieve test for three translates](primitive-triple-sieve-test.md). Then there exists $g\in\mathbb F_q$ such that each of $g$, $g+1$ and $(g+1)+1$ is nonzero and has multiplicative order $q-1$.

## Depends on

- [The numerical sieve test](primitive-triple-sieve-test.md), including the case in which every prime dividing $q-1$ divides $e$.
- [The field of prime-power order](../../finite-field-existence.md) and [multiplicative order](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md).

## Proof depends on

- [Multiplicative characters](../../../../NumberTheory/exponential-sums/multiplicative-characters-extended-by-zero/the-multiplicative-character-structure-on-a-mono.md), including the convention that even the principal character vanishes at zero.
- [The Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md) and [Euler's totient](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md), for the character weights in (2) and Lemma 1.
- The three-translate character-sum estimate of Lemma 2, the lower bound of Lemma 3, the one-prime error estimate of Lemma 4 and the counting inequality of Lemma 5, all with $n=3$.

## Expansion

Separate the character formula for three possibly different divisors from the Weil estimate for the shifts $0,1,2$. For a divisor $d$ of $q-1$, the $d$-free elements are the nonzero elements that are not $k$-th powers for any divisor $k>1$ of $d$. Give separate bounds for the count with all three entries $e$-free and for the change when one entry must be $\ell e$-free for a prime $\ell\mid q-1$ not dividing $e$. Include the sieve inequality over all three positions and all such primes.

## Sources

- Stephen D. Cohen, Tomás Oliveira e Silva and Tim Trudgian, [*On consecutive primitive elements in a finite field*](https://arxiv.org/pdf/1410.6210v1), *Bulletin of the London Mathematical Society* **47** (2015), 418–426. In arXiv:1410.6210v1, §2, equation (2) and Lemmas 1–3, pp. 2–4; §3, Lemmas 4–5 and Theorem 5, pp. 5–6, specialized to $n=3$.
