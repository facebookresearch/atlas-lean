# Luby–Rackoff theorem

Three rounds of a Feistel network whose round functions are a pseudorandom function under independent keys form a pseudorandom permutation on blocks of twice the length.

Let $X = \{0,1\}^n$ with bitwise exclusive or $\oplus$, let $N = |X| = 2^n$, and let $F$ be a keyed function over $(K, X, X)$. For $k \in K$, the [Feistel round](../feistel-rounds/feistel-round.md) with round function $F(k, \cdot)$ is the permutation of $X^2$

$$
\varphi_k(a, b) = \big(b,\ a \oplus F(k, b)\big).
$$

The *Luby–Rackoff cipher* has key space $K^3$ and block space $X^2$, and encrypts with $E((k_1, k_2, k_3), \cdot) = \varphi_{k_3} \circ \varphi_{k_2} \circ \varphi_{k_1}$, which [is a permutation of $X^2$](../feistel-rounds/feistel3-bijective.md) for every key. Written out, $(u, v)$ encrypts to $(x, y)$ with $w = u \oplus F(k_1, v)$, $x = v \oplus F(k_2, w)$ and $y = w \oplus F(k_3, x)$.

**Theorem.** For every adversary $A$ that makes at most $Q$ queries to the encryption permutation, with the keys $k_1, k_2, k_3$ independent and uniform, there is a [PRF](../pseudorandom-functions/prf-advantage.md) adversary $B$ against $F$, an elementary wrapper around $A$ (it runs $A$ and adds only a small amount of work), such that the [PRP advantage](../pseudorandom-permutations/prp-advantage.md) of $A$ against $E$ satisfies

$$
\mathrm{Adv}^{\mathrm{PRP}}[A, E] \le 3 \cdot \mathrm{Adv}^{\mathrm{PRF}}[B, F] + \frac{Q^2}{N} + \frac{Q^2}{2N^2}.
$$

Consequently, for a family indexed by a security parameter in which $F$ is a secure PRF and $N$ is superpolynomial, the Luby–Rackoff cipher is a secure pseudorandom permutation on $2n$-bit blocks.

## Depends on

- [Feistel round](../feistel-rounds/feistel-round.md)
- [Three Feistel rounds are a bijection](../feistel-rounds/feistel3-bijective.md)
- [PRF advantage](../pseudorandom-functions/prf-advantage.md)
- [PRP advantage](../pseudorandom-permutations/prp-advantage.md)

## Proof depends on

- [Switching lemma for distinguishers with uniform coins, birthday form](../pseudorandom-permutations/abs-prf-rand-sub-prp-rand-le-birthday.md)
- [Lazy random function](../../security-games/lazy-sampling-and-the-prp-prf-switching-lemma/lazy-rf.md)

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://toc.cryptobook.us/>, Section 4.5 (the Luby–Rackoff cipher and its round function $\varphi_k$) and Theorem 4.9; the node this page replaces cited the same theorem in version 0.4
- M. Luby and C. Rackoff, "How to construct pseudorandom permutations from pseudorandom functions", *SIAM Journal on Computing* 17(2):373–386, 1988
