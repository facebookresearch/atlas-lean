# The encrypted CBC-MAC is a pseudorandom function on variable-length messages

Encrypting the output of the CBC chain with an independent key turns CBC, which is secure only on prefix-free inputs, into a pseudorandom function on all messages of at most $\ell$ blocks.

Let $X = \{0,1\}^n$ with bitwise exclusive or $\oplus$, let $F$ be a keyed function over $(K, X, X)$ and let $\ell \ge 1$ be a length bound. For a key $k \in K$ and a message $m = (a_1, \dots, a_v) \in X^{\le \ell}$ of $v \in \{0, \dots, \ell\}$ blocks, the [CBC chain](../cbc-mac-and-mac-security/cbc-mac.md) sets $t_0 = 0^n$ and $t_i = F(k, a_i \oplus t_{i-1})$ for $i = 1, \dots, v$, and outputs $\mathrm{CBC}(k, m) = t_v$. The *encrypted CBC-MAC* is the keyed function over $(K^2, X^{\le \ell}, X)$ given by

$$
\mathrm{ECBC}\big((k_1, k_2), m\big) = F\big(k_2, \mathrm{CBC}(k_1, m)\big).
$$

**Theorem.** For every [PRF adversary](../pseudorandom-functions/prf-advantage.md) $A$ against ECBC that makes at most $Q$ queries, there are PRF adversaries $B_1$ and $B_2$ against $F$, each an [elementary wrapper](../../security-games/asymptotic-security/elementary-wrappers.md) around $A$, such that

$$
\mathrm{PRFadv}[A, \mathrm{ECBC}] \le \mathrm{PRFadv}[B_1, F] + \mathrm{PRFadv}[B_2, F] + \frac{(Q(\ell + 1))^2 + Q^2}{2|X|}.
$$

In particular, if $F$ is a [secure PRF](../pseudorandom-functions/prfsecure.md), that is, PRF-secure relative to the class of probabilistic polynomial-time distinguishers ([efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)), $|X|$ is superpolynomial and $\ell$ is polynomially bounded, then ECBC is a secure PRF in the same sense over $(K^2, X^{\le \ell}, X)$.

## Depends on

- [CBC-MAC](../cbc-mac-and-mac-security/cbc-mac.md)
- [PRF advantage](../pseudorandom-functions/prf-advantage.md)
- [Asymptotic PRF security relative to a class of distinguishers](../pseudorandom-functions/prfsecure.md)
- [Efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)
- [Elementary wrappers](../../security-games/asymptotic-security/elementary-wrappers.md)

## Proof depends on

- [CBC-MAC is a prefix-free PRF](../cbc-mac-and-mac-security/cbc-mac-is-a-prefix-free-prf.md)
- [An extendable prefix-free PRF is a computational universal hash](../computational-universal-hashing/extendable-prefix-free-prf-is-universal.md)
- [Hash-then-PRF composition from a computational universal hash](../cbc-mac-and-mac-security/hash-then-prf-composition.md)

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://toc.cryptobook.us/>, Section 6.4.1 (the CBC chain) and Theorem 6.6 (ECBC security), Section 6.5.1.1; the proof, through Theorem 6.5, is in Section 7.3.1.
