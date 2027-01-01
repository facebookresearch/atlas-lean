# A lower bound uniform in the two prescribed traces

Let $q$ be a prime power and $n$ a positive integer. For any $a,b\in\mathbb F_q$ and any positive $e\mid(q^n-1)$, the number $N_e(a,b)$ of nonzero witnesses for an $e$-free reciprocal sum satisfies

$$N_e\ \ge\ \theta(e)q^{n/2}\left(q^{n/2-2}-2^{\omega(e)+2}\right),\qquad \theta(e)=\frac{\varphi(e)}{e}.$$

Here $\omega(e)$ counts **distinct** prime divisors of $e$. In particular, the strict inequality

$$q^{n/2-2}>2^{\omega(q^n-1)+2}$$

is sufficient for a primitive reciprocal sum for every trace pair. This sufficient condition is not asserted to be necessary.

## Depends on

- [The exact character count for a primitive reciprocal sum](counting-witnesses.md)
- [Detecting power freeness by multiplicative characters](multiplicative-indicator.md)
- [Euler's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

- [The exact character count for a primitive reciprocal sum](counting-witnesses.md)
- [Detecting power freeness by multiplicative characters](multiplicative-indicator.md)
- [An additive-character test for both prescribed traces](two-trace-indicator.md)
- [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md), for vanishing on nonsquarefree divisors.
- [Number of fixed-cardinality subsets](../../../../../SetTheory/finite-sets/card-powerset-card.md), for counting subsets of the distinct prime divisors.

## Expansion

Expand the count into mixed character sums as in equation (3). The required bounds distinguish the trivial term and the remaining character and parameter choices. The estimates for the rational functions $ux+v/x$ and $x+1/x$ and the aggregation of their contributions are remaining proof inputs; the exact count alone does not imply the inequality.

## Sources

- A. R. Booker, S. D. Cohen, N. Leong and T. Trudgian, [*Primitive elements with prescribed traces*](https://arxiv.org/pdf/2112.10268v2), arXiv:2112.10268v2 (27 March 2022), §3, Theorem 3.1 and equation (1), p. 4, with its proof and the definition of $\omega$ on p. 2. Published in *Finite Fields and Their Applications* 84 (2022), 102094.
