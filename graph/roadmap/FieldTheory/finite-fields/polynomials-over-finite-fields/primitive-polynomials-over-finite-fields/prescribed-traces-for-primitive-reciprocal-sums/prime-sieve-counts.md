# Combining counts for the missing prime divisors

Fix $q$, $n\ge1$, and the ordered traces $a,b\in\mathbb F_q$. Choose a positive divisor $k$ of $q^n-1$, and list the distinct primes dividing $q^n-1$ but not $k$ as $p_1,\ldots,p_s$. With $N=N_{q^n-1}(a,b)$, and with each count taken for the same $a,b$, one has

$$N\ \ge\ \sum_{i=1}^{s}N_{kp_i}-(s-1)N_k.$$

When there are no missing primes the sum is empty. The sieve adds prime conditions on the same reciprocal sum, not on different choices of the trace pair.

## Depends on

- [Power freeness in the multiplicative group of a finite field](power-freeness.md)
- [The exact character count for a primitive reciprocal sum](counting-witnesses.md)

## Proof depends on

- [Power freeness in the multiplicative group of a finite field](power-freeness.md)
- [The exact character count for a primitive reciprocal sum](counting-witnesses.md)

## Expansion

Within the witnesses for $k$-freeness, impose each missing prime condition on the reciprocal sum. A witness satisfying every condition is fully primitive, and a witness missing at least one contributes at most zero after subtracting $s-1$ copies of the base count.

## Sources

- A. R. Booker, S. D. Cohen, N. Leong and T. Trudgian, [*Primitive elements with prescribed traces*](https://arxiv.org/pdf/2112.10268v2), arXiv:2112.10268v2 (27 March 2022), §3.1, Lemma 3.2, equation (4), p. 5 (first inequality). Published in *Finite Fields and Their Applications* 84 (2022), 102094.
