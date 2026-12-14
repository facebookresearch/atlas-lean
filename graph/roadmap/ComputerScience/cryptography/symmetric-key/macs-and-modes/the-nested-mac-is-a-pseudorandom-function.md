# The nested MAC is a pseudorandom function on variable-length messages

Encrypting the output of the cascade with an independent key turns the cascade, which is secure only on prefix-free inputs, into a pseudorandom function on all messages of at most $\ell$ blocks.

Let $F$ be a keyed function over $(K, X, K)$, whose outputs are keys, let $g : K \to X$ be an efficiently computable injection, and let $\ell \ge 1$ be a length bound. For a key $k \in K$ and a message $m = (a_1, \dots, a_v) \in X^{\le \ell}$ of $v \in \{0, \dots, \ell\}$ blocks, the *cascade* sets $t_0 = k$ and $t_i = F(t_{i-1}, a_i)$ for $i = 1, \dots, v$, and outputs $\mathrm{Cascade}(k, m) = t_v$. The *nested MAC* is the keyed function over $(K^2, X^{\le \ell}, K)$ given by

$$
\mathrm{NMAC}\big((k_1, k_2), m\big) = F\big(k_2, g(\mathrm{Cascade}(k_1, m))\big).
$$

**Theorem.** For every [PRF adversary](../pseudorandom-functions/prf-advantage.md) $A$ against NMAC that makes at most $Q$ queries, there are PRF adversaries $B_1$ and $B_2$ against $F$, each an [elementary wrapper](../../security-games/asymptotic-security/elementary-wrappers.md) around $A$, such that

$$
\mathrm{PRFadv}[A, \mathrm{NMAC}] \le Q(\ell + 1) \cdot \mathrm{PRFadv}[B_1, F] + \mathrm{PRFadv}[B_2, F] + \frac{Q^2}{2|K|}.
$$

In particular, if $F$ is a [secure PRF](../pseudorandom-functions/prfsecure.md), that is, PRF-secure relative to the class of probabilistic polynomial-time distinguishers ([efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)), and $\ell$ is polynomially bounded, then NMAC is a secure PRF in the same sense over $(K^2, X^{\le \ell}, K)$.

## Depends on

- [PRF advantage](../pseudorandom-functions/prf-advantage.md)
- [Asymptotic PRF security relative to a class of distinguishers](../pseudorandom-functions/prfsecure.md)
- [Efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)
- [Elementary wrappers](../../security-games/asymptotic-security/elementary-wrappers.md)

## Proof depends on

- [The cascade construction is a prefix-free pseudorandom function](../pseudorandom-function-constructions/cascade-is-a-prefix-free-prf.md)
- [An extendable prefix-free PRF is a computational universal hash](../computational-universal-hashing/extendable-prefix-free-prf-is-universal.md)
- [Hash-then-PRF composition from a computational universal hash](../cbc-mac-and-mac-security/hash-then-prf-composition.md)

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://toc.cryptobook.us/>, Section 6.4.2 (the cascade) and Theorem 6.7 (NMAC security), Section 6.5.1.2; the proof, through Theorem 6.5, is in Section 7.3.1.
- M. Bellare, R. Canetti and H. Krawczyk, "Keying hash functions for message authentication", *CRYPTO 1996*, LNCS 1109, Springer, 1996
