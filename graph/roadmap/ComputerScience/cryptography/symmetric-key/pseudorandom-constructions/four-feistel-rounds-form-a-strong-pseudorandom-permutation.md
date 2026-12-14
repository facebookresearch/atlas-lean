# Four Feistel rounds form a strong pseudorandom permutation

Four rounds of a Feistel network whose round functions are a pseudorandom function under independent keys form a strong pseudorandom permutation on blocks of twice the length, secure against queries to the permutation and to its inverse.

Let $X = \{0,1\}^n$ with bitwise exclusive or $\oplus$, let $K$ be a finite nonempty key space and let $F$ be a keyed function over $(K, X, X)$. For $k \in K$, the [Feistel round](../feistel-rounds/feistel-round.md) with round function $F(k, \cdot)$ is the permutation of $X^2$

$$
\varphi_k(a, b) = \big(b,\ a \oplus F(k, b)\big).
$$

The *four-round Luby–Rackoff cipher* has key space $K^4$ and block space $X^2$; it encrypts with $E((k_1, k_2, k_3, k_4), \cdot) = \varphi_{k_4} \circ \varphi_{k_3} \circ \varphi_{k_2} \circ \varphi_{k_1}$ and decrypts with the inverse permutation.

**Theorem.** Take a family indexed by the security parameter $n$ in which $F$ is a [secure PRF](../pseudorandom-functions/prfsecure.md), PRF-secure relative to the class of probabilistic polynomial-time distinguishers ([efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)). With $k_1, k_2, k_3, k_4$ independent and uniform in $K$, the four-round Luby–Rackoff cipher is a [strong pseudorandom permutation](../block-ciphers-and-strong-prps/strong-pseudorandom-permutation.md) on $2n$-bit blocks: every efficient adversary with oracle access to $E((k_1, k_2, k_3, k_4), \cdot)$ and to its inverse has [negligible advantage](../../security-games/asymptotic-security/negligible-adv.md) in distinguishing this pair of oracles from a uniform permutation of $X^2$ and its inverse.

## Depends on

- [Feistel round](../feistel-rounds/feistel-round.md)
- [Asymptotic PRF security relative to a class of distinguishers](../pseudorandom-functions/prfsecure.md)
- [Efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)
- [Negligible advantage](../../security-games/asymptotic-security/negligible-adv.md)
- [Strong pseudorandom permutation](../block-ciphers-and-strong-prps/strong-pseudorandom-permutation.md)

## Proof depends on

- [PRF advantage](../pseudorandom-functions/prf-advantage.md)

## Expansion

A good expansion adds a page for the pending prerequisite below.

- Proof prerequisite: with the four round functions replaced by independent uniform random functions, the four-round cipher and its inverse are statistically indistinguishable from a uniform permutation of $X^2$ and its inverse for any adversary making polynomially many queries (Naor and Reingold, Theorem 5.2, applied in Section 5.2 with Feistel permutations as its first and last rounds).

## Sources

- M. Naor and O. Reingold, "On the construction of pseudo-random permutations: Luby–Rackoff revisited", *Journal of Cryptology* 12(1):29–66, 1999, doi:10.1007/PL00003817; locators are to IACR ePrint 1996/011's version of February 1997, <https://eprint.iacr.org/1996/011>: Section 1 (the four-round LR-Construction gives strong pseudo-random permutations), Definition 2.6, Theorems 3.1 and 5.2, and Section 5.2 ("By using Feistel permutations to construct $H^1$ and $H^2$ we get the original LR-Construction as a special case ... Thus, the proof of security in Section 3 also holds for the original LR-Construction").
- M. Luby and C. Rackoff, "How to construct pseudorandom permutations from pseudorandom functions", *SIAM Journal on Computing* 17(2):373–386, 1988, who introduced the construction.
