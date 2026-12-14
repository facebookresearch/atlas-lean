# CBC-MAC

Let $X$ be an additive commutative group and $p : X \to X$ an arbitrary map. The (raw, zero-IV) *CBC-MAC* of an $\ell$-block message $m = m_1 \| \cdots \| m_\ell \in X^\ell$ is the [CBC-MAC chaining](../cbc-mac/cbc-mac-from.md) started at $0$:

$$
t_0 = 0, \qquad t_j = p(t_{j-1} + m_j), \qquad \text{tag} = t_\ell .
$$

The empty message has tag $0$. For a positive block count, the tag is the last block of the CBC chain with initial value $0$; when $p$ is the block encryption map, this is the last ciphertext block. As a [message authentication code](../../security-games/generic-security-games/macscheme.md), $p$ is a keyed function $F(k, \cdot)$, typically a [pseudorandom function](../pseudorandom-functions/prf-advantage.md) $F : K \times \{0,1\}^n \to \{0,1\}^n$, with $X = \{0,1\}^n$ and $+$ the bitwise exclusive or $\oplus$.

The [length-prepended variant](length-prepended-cbc-mac.md) evaluates CBC-MAC on $\langle \ell \rangle \| m_1 \| \cdots \| m_\ell$, with the block count $\ell$ encoded in a single $n$-bit block. For the ordinary unsigned encoding this requires $0\le\ell<2^n$. The prefix block is not part of the linked raw construction.

## Sources

- J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 2nd ed., Construction 4.11, for the keyed, positive-length construction. The Lean definition allows an arbitrary map and an empty message.
- M. Bellare, J. Kilian and P. Rogaway, "The Security of the Cipher Block Chaining Message Authentication Code", Journal of Computer and System Sciences 61(3), 2000.
- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
