# The RSA assumption with a uniform unit preimage

An RSA key consists of distinct primes $p$ and $q$, the modulus $N = pq$ and exponents $e$ and $d$ with $ed \equiv 1$ modulo $p - 1$ and modulo $q - 1$; keys are drawn from a distribution on RSA keys. An inverter $A$ is a function of the public key $(N, e)$, a challenge $y \in \mathbb{Z}_N$ and coins drawn uniformly from a nonempty finite set, with values in $\mathbb{Z}_N$. In the *standard RSA game*, $y = x^e$ for a uniform $x \in \mathbb{Z}_N$, and the inverter wins when it outputs $x$; in the *unit variant*, $x$ is uniform in the units $\mathbb{Z}_N^*$ instead. From an inverter $A$, let $B_A$ be the inverter that, on a challenge $y$ with $\gcd(y, N) = 1$, runs $A$; on $y = 0$ outputs $0$; and on any other $y$ computes an $e$-th root of $y$ from the factorization $N = g \cdot (N/g)$, where $g = \gcd(y, N)$. Then:

1. for every key distribution and every inverter, the unit variant is the RSA-inversion experiment, whose challenge is a uniform unit $y$ and which the inverter wins with any $x$ such that $x^e = y$;
2. for every key distribution and every inverter $A$, the inverter $B_A$ wins the standard game with at least the probability with which $A$ wins the RSA-inversion experiment;
3. for every family of key distributions indexed by a security parameter $k$, every family of coin sets and every class of admissible inverter families that $A \mapsto B_A$ maps into itself: if every admissible family has negligible success probability in the standard game, then every admissible family has negligible success probability in the RSA-inversion experiment;
4. for every key whose primes both have at least $\ell$ bits, the uniform law on $\mathbb{Z}_N$ and the image of the uniform law on $\mathbb{Z}_N^*$ are at statistical distance less than $4/2^\ell$;
5. if every key that the distribution outputs with positive probability has primes of at least $\ell$ bits, then every inverter's success probability in the standard game is at most its success probability in the RSA-inversion experiment plus $4/2^\ell$;
6. for every family of key distributions indexed by a security parameter $k$ such that every key that the $k$-th distribution outputs with positive probability has primes of at least $k$ bits, every family of coin sets and every class of admissible inverter families: if every admissible family has negligible success probability in the RSA-inversion experiment, then every admissible family has negligible success probability in the standard game.

## Remarks

Boneh and Shoup state the RSA assumption with Attack Game 10.3, for parameters $\ell > 2$ and odd $e > 2$ and an RSA modulus generated as the product of two $\ell$-bit primes, and consider in Section 10.6.2 the variant in which the challenger chooses $x$ uniformly in $\mathbb{Z}_N^*$. Their Theorem 10.5 is item 2, with $B_A$ the elementary wrapper of its proof; their Exercise 10.25 bounds the statistical distance of item 4 by $2^{-(\ell - 2)}$, and Exercise 10.26 asks for the converse of Theorem 10.5, a bound of the standard advantage of an adversary by the unit-variant advantage of another plus $2^{-(\ell - 2)}$, which item 5 gives with the same inverter. Here keys come from any distribution on RSA keys, and the efficient adversaries of the assumption are any class of admissible inverter families.

Items 3 and 6 are the two directions: the standard RSA assumption implies the unit variant, for every key distribution on valid RSA parameters and every class of admissible inverters closed under $A \mapsto B_A$, and, when the primes have at least $k$ bits, the unit variant implies the standard assumption.

## Proof sketch

(Items 2 and 3) Given $y = x^e$ for uniform $x \in \mathbb{Z}_N$: if $y = 0$ then $x = 0$; if $1 < \gcd(y, N) < N$ the inverter factors $N$ and inverts directly; otherwise $x$ is a uniform unit. (Items 4 to 6) $|\mathbb{Z}_N \setminus \mathbb{Z}_N^*| = p + q - 1$, a fraction below $4/2^\ell$.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
