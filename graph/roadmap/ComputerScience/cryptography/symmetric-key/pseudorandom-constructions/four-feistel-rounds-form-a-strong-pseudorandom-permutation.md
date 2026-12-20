# Four Feistel rounds form a strong pseudorandom permutation

Four rounds of a Feistel network whose round functions are a pseudorandom function under independent keys form a strong pseudorandom permutation on blocks of twice the length, secure against queries to the permutation and to its inverse.

Fix a polynomial $\kappa$. For each security parameter $n$, let $X_n = \{0,1\}^n$ with bitwise exclusive or $\oplus$, let $K_n = \{0,1\}^{\kappa(n)}$ and let $F_n$ be a keyed function over $(K_n, X_n, X_n)$. For $k \in K_n$, the [Feistel round](../feistel-rounds/feistel-round.md) with round function $F_n(k, \cdot)$ is the permutation of $X_n^2$

$$
\varphi_k(a, b) = \big(b,\ a \oplus F_n(k, b)\big).
$$

The *four-round Luby–Rackoff cipher* has key space $K_n^4$ and block space $X_n^2$; it encrypts with $E((k_1, k_2, k_3, k_4), \cdot) = \varphi_{k_4} \circ \varphi_{k_3} \circ \varphi_{k_2} \circ \varphi_{k_1}$ and decrypts with the inverse permutation.

**Theorem.** Suppose that $F = (F_n)_n$ is efficiently computable, $F_n(k, x)$ being computable in deterministic polynomial time in $n$, and that $F$ is a [secure PRF](../pseudorandom-functions/prfsecure.md), PRF-secure relative to the class of probabilistic polynomial-time distinguishers ([efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)). Then the four-round encryption and its inverse are computable in deterministic polynomial time, so the four-round Luby–Rackoff cipher is a [block cipher](../block-ciphers-and-strong-prps/block-cipher.md) on $2n$-bit blocks with $4\kappa(n)$-bit keys; and with $k_1, k_2, k_3, k_4$ independent and uniform in $K_n$, it is a [strong pseudorandom permutation](../block-ciphers-and-strong-prps/strong-pseudorandom-permutation.md): every efficient adversary with oracle access to $E((k_1, k_2, k_3, k_4), \cdot)$ and to its inverse has [negligible advantage](../../security-games/asymptotic-security/negligible-adv.md) in distinguishing this pair of oracles from a uniform permutation of $X_n^2$ and its inverse.

## Depends on

- [Feistel round](../feistel-rounds/feistel-round.md)
- [Asymptotic PRF security relative to a class of distinguishers](../pseudorandom-functions/prfsecure.md)
- [Efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)
- [Negligible advantage](../../security-games/asymptotic-security/negligible-adv.md)
- [Block cipher (uniform family)](../block-ciphers-and-strong-prps/block-cipher.md)
- [Strong pseudorandom permutation](../block-ciphers-and-strong-prps/strong-pseudorandom-permutation.md)

## Proof depends on

- [PRF advantage](../pseudorandom-functions/prf-advantage.md)

## Expansion

A good expansion adds a page for the pending prerequisite below.

- Proof prerequisite: with the four round functions replaced by independent uniform random functions $X_n \to X_n$, every oracle machine, efficient or not, that makes at most $m$ queries to the four-round permutation and its inverse distinguishes this pair from a uniform permutation of $X_n^2$ and its inverse with advantage less than $m^2/2^n + m^2/2^{2n}$ (Naor and Reingold, Theorem 5.2 with $\varepsilon = 2^{-n}$; Section 5.2 takes its first and last permutations to be Feistel permutations of random functions, which satisfy its hypothesis because a uniform random function is $2^{-n}$-AXU$_2$ in the sense of Definition 5.1).

## Sources

- M. Naor and O. Reingold, "On the construction of pseudorandom permutations: Luby–Rackoff revisited", *Journal of Cryptology* 12(1):29–66, 1999, doi:[10.1007/PL00003817](https://doi.org/10.1007/PL00003817); locators are to this journal version: Section 1 and Section 2.2.1 (four Feistel rounds with independent pseudorandom round functions give a strong pseudorandom permutation); Section 2.2.2 with Definitions 2.5 and 2.7 (pseudorandom function ensembles and strong pseudorandom permutation ensembles are efficiently computable ensembles, whose keys are sampled and whose functions are evaluated in polynomial time); Section 2.1, after Definition 2.1 (a Feistel permutation is as easy to invert as to compute); Theorem 3.1 and the hybrid argument after the proof of Theorem 3.2, p. 44, in which the distinguisher against the pseudorandom function evaluates the other round functions itself; Theorem 5.2 and Section 5.2, pp. 49–50 (Feistel permutations of random functions as the first and last permutations give the original four-round construction as a special case of the construction proved secure in Section 3).
- M. Luby and C. Rackoff, "How to construct pseudorandom permutations from pseudorandom functions", *SIAM Journal on Computing* 17(2):373–386, 1988, who introduced the construction.
