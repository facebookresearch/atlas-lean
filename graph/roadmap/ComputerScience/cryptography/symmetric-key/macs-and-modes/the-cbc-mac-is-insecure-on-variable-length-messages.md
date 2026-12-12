# The CBC-MAC is insecure on variable-length messages

Used directly as a MAC on messages of different lengths, CBC admits a forgery from a single tagging query: the tag of a one-block message is also the tag of a two-block message built from it.

Let $X = \{0,1\}^n$ with bitwise exclusive or $\oplus$ and let $F$ be a keyed function over $(K, X, X)$. For a key $k$ and a message $m = (a_1, \dots, a_v) \in X^{\le \ell}$, the *CBC chain* sets $t_0 = 0^n$ and $t_i = F(k, a_i \oplus t_{i-1})$ for $i = 1, \dots, v$, and outputs $\mathrm{CBC}(k, m) = t_v$.

**Theorem.** For every key $k \in K$ and every block $a_1 \in X$, writing $t = \mathrm{CBC}(k, (a_1)) = F(k, a_1)$,

$$
\mathrm{CBC}\big(k, (a_1, a_1 \oplus t)\big) = F(k, t \oplus a_1 \oplus t) = t .
$$

Hence, for every length bound $\ell \ge 2$, the forger that requests the tag $t$ of the one-block message $(a_1)$ and outputs $\big((a_1, a_1 \oplus t), t\big)$ wins the [existential-forgery experiment](../pseudorandom-functions/mac-game.md) for the MAC $\mathrm{Mac}_k(m) = \mathrm{CBC}(k, m)$ on $X^{\le \ell}$ with probability $1$, whatever $F$ is. So this MAC is not secure, and when $|X| = 2^n$ is superpolynomial, CBC is not a [secure PRF](../pseudorandom-functions/prfsecure.md) over $(K, X^{\le \ell}, X)$, since a secure PRF with superpolynomial output space gives a secure MAC.

## Depends on

- [The MAC forgery experiment](../pseudorandom-functions/mac-game.md)
- [Asymptotic PRF security relative to a class of distinguishers](../pseudorandom-functions/prfsecure.md)

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://toc.cryptobook.us/>, Section 6.4.3 ("An attack on CBC", with the conclusion that CBC cannot be a secure PRF) and Theorem 6.2 (a secure PRF with super-poly output space gives a secure MAC).
