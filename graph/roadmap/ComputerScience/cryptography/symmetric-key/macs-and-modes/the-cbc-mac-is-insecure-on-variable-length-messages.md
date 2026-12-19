# The CBC-MAC is insecure on variable-length messages

Used directly as a MAC on messages of different lengths, CBC admits a forgery from a single tagging query: the tag of a one-block message is also the tag of a two-block message built from it.

Let $X = \{0,1\}^n$ with bitwise exclusive or $\oplus$, let $F$ be an arbitrary keyed function over $(K, X, X)$, not necessarily a permutation in its input, and let $\ell \ge 2$ be a length bound. For a key $k$ and a message $m = (a_1, \dots, a_v) \in X^{\le \ell}$, the [CBC chain](../cbc-mac-and-mac-security/cbc-mac.md) sets $t_0 = 0^n$ and $t_i = F(k, a_i \oplus t_{i-1})$ for $i = 1, \dots, v$, and outputs $\mathrm{CBC}(k, m) = t_v$.

**Theorem.** For every key $k \in K$ and every block $a_1 \in X$, writing $t = \mathrm{CBC}(k, (a_1)) = F(k, a_1)$,

$$
\mathrm{CBC}\big(k, (a_1, a_1 \oplus t)\big) = F(k, t \oplus a_1 \oplus t) = t .
$$

Hence the forger that requests the tag $t$ of the one-block message $(a_1)$ and outputs $\big((a_1, a_1 \oplus t), t\big)$ wins the [existential-forgery experiment](../pseudorandom-functions/mac-game.md) for the MAC $\mathrm{Mac}_k(m) = \mathrm{CBC}(k, m)$ on $X^{\le \ell}$ with probability $1$, whatever $F$ is. So this MAC is not a secure MAC, that is, not one against which every efficient forger has [negligible](../../security-games/asymptotic-security/negligible-adv.md) forgery advantage ([asymptotic security](../../security-games/asymptotic-security/asymptotically-secure.md) for [efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)), since this forger is efficient and makes one query.

When $|X| = 2^n$ is superpolynomial, CBC is therefore not a [secure PRF](../pseudorandom-functions/prfsecure.md) over $(K, X^{\le \ell}, X)$: it is not PRF-secure relative to the class of probabilistic polynomial-time distinguishers ([efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)), because a secure PRF with superpolynomial output space gives a secure MAC in that sense.

## Depends on

- [CBC-MAC](../cbc-mac-and-mac-security/cbc-mac.md)
- [The MAC forgery experiment](../pseudorandom-functions/mac-game.md)
- [Asymptotic security](../../security-games/asymptotic-security/asymptotically-secure.md)
- [Negligible advantage](../../security-games/asymptotic-security/negligible-adv.md)
- [Efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)
- [Asymptotic PRF security relative to a class of distinguishers](../pseudorandom-functions/prfsecure.md)

## Proof depends on

- [The MAC from a PRF, concrete security](../pseudorandom-functions/mac-game-le.md)

## Related topics

- [Basic CBC-MAC is insecure for variable-length messages](../cbc-mac/mac-advantage-length-ext-forger.md): the same one-query forgery, with advantage exactly $1$, for a block cipher, a permutation of an additive commutative group, in place of $F(k, \cdot)$

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://toc.cryptobook.us/>, Section 6.4.3 ("An attack on CBC", with the conclusion that CBC cannot be a secure PRF) and Theorem 6.2 (a secure PRF with super-poly output space gives a secure MAC).
