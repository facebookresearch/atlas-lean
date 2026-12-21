# Collision-resistant hashing from the discrete logarithm

For each $n \in \mathbb{N}$ let $G_n$ be a commutative group, $q_n$ a prime and $g_n \in G_n$ with $g_n^{q_n} = 1$ and $g_n \ne 1$ (for instance a generator of a group of prime order $q_n$), and let $S_n$ be a finite nonempty set; exponents are in $\mathbb{Z}/q_n$. The hash family $H$ at $n$ draws its key $h = g_n^{\alpha}$ for a uniform $\alpha \in \mathbb{Z}/q_n$ and maps $(a, b) \in (\mathbb{Z}/q_n)^2$ to $H_h(a, b) = g_n^a h^b$; a collision of $H_h$ is a pair of inputs $(a, b) \ne (a', b')$ with $H_h(a, b) = H_h(a', b')$. A collision finder $A$ with coins in $S_n$ maps a key $h$ and coins $s$ to a pair of inputs $A(h, s)$, and its collision advantage is the probability that $A(h, s)$ is a collision of $H_h$ for a key and coins drawn independently. The discrete-logarithm algorithm $B_A$ made from $A$ maps $h$ and $s$ to $(a - a')(b' - b)^{-1}$ for $((a, b), (a', b')) = A(h, s)$, with $0^{-1} = 0$. The advantage of a discrete-logarithm algorithm is its success probability in the [discrete-logarithm experiment](../../public-key/hardness-assumptions/dlog-game.md). Then:

1. for all $n$ and $\alpha \in \mathbb{Z}/q_n$, every collision $(a, b) \ne (a', b')$ of $H_{g_n^{\alpha}}$ has $b \ne b'$ and $\alpha = (a - a')/(b' - b)$;
2. for all $n$ and every collision finder $A$ with coins uniform on $S_n$, the collision advantage of $A$ is at most the discrete-logarithm advantage of $B_A$;
3. for any class of admissible families of collision finders with uniform coins and any class of admissible families of discrete-logarithm algorithms such that the algorithms $B_{A_n}$ made from an admissible family form an admissible family: if every admissible family of discrete-logarithm algorithms has negligible advantage (the discrete-logarithm assumption), then every admissible family of collision finders has negligible collision advantage, that is, $H$ is [collision resistant](../../security-games/collision-resistant-and-target-collision-resista/collision-resistant.md) relative to that class.

## Expansion

From $g^a h^b = g^{a'} h^{b'}$ we get $g^{a - a'} = h^{b' - b}$; $b \ne b'$ since otherwise $a = a'$, so the discrete logarithm of $h$ is computed in $\mathbb{Z}_q$. The collision advantage is bounded through the [computational binding of Pedersen commitments from the discrete logarithm](../../signatures-and-protocols/commitment-schemes/pedersen-commitments-perfect-hiding-and-binding/binding-advantage-le.md).

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
- T. P. Pedersen, "Non-Interactive and Information-Theoretic Secure Verifiable Secret Sharing", Advances in Cryptology (CRYPTO 1991), LNCS 576, 1992.
