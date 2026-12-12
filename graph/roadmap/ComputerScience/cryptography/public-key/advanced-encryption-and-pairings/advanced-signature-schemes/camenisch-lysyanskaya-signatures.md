# Camenisch–Lysyanskaya signatures from bilinear maps

Camenisch and Lysyanskaya gave signature schemes in bilinear groups whose security is equivalent to the LRSW assumption and whose signatures can be re-randomized, the basis of efficient anonymous credentials.

**Theorem (Camenisch–Lysyanskaya, 2004).** Let $G, G_T$ be groups of prime order $q$ with generator $g$ and non-degenerate bilinear map $e : G \times G \to G_T$. In scheme A, the secret key is $(x, y)$ with $x, y \in \mathbb{Z}_q$ uniform and the public key is $(X, Y) = (g^x, g^y)$. Messages are elements $m \in \mathbb{Z}_q^* = \mathbb{Z}_q \setminus \{0\}$. To sign $m \in \mathbb{Z}_q^*$, choose $a \in G \setminus \{1\}$ uniformly and output $\sigma = (a, b, c) = (a, a^y, a^{x + m x y})$; verification accepts a triple $(a, b, c) \in G^3$ on $m \in \mathbb{Z}_q^*$ if $a$ is not the identity element of $G$, $e(a, Y) = e(g, b)$ and $e(X, a) \cdot e(X, b)^m = e(g, c)$. The LRSW assumption states that, given $(X, Y)$ and access to an oracle that on input $m \in \mathbb{Z}_q^*$ returns $(a, a^y, a^{x + m x y})$ for a fresh uniform $a \in G \setminus \{1\}$, no probabilistic polynomial-time algorithm outputs, with non-negligible probability, a tuple $(m, a, b, c)$ with $m \in \mathbb{Z}_q^*$ not queried to the oracle, $a$ not the identity, $b = a^y$ and $c = a^{x + m x y}$. Then scheme A, with message space $\mathbb{Z}_q^*$ for both the signing oracle and the forgery, is existentially unforgeable under adaptive chosen-message attacks if and only if the LRSW assumption holds. (The message $0$ must be excluded from both: anyone can produce $(g^r, Y^r, X^r)$, which passes verification for $m = 0$.) Moreover, every valid signature $(a, b, c)$ on $m$ can be re-randomized to $(a^r, b^r, c^r)$ for uniform $r \in \mathbb{Z}_q^*$, which is a uniformly distributed valid signature on $m$.

## Expansion

With the common message space $\mathbb{Z}_q^*$, the equivalence is almost definitional. The signing oracle of scheme A is exactly the LRSW oracle, and a forgery (a valid triple on an unqueried $m \in \mathbb{Z}_q^*$, with $a$ not the identity) is exactly an LRSW solution. Verification of a triple with $b = a^y$ and $c = a^{x+mxy}$ succeeds by bilinearity: $e(a, Y) = e(a, g)^y = e(g, b)$, and $e(X, a)\, e(X, b)^m = e(g, a)^{x + m x y} = e(g, c)$. Conversely, for $a \ne 1$ in a group of prime order, the two pairing equations force $b = a^y$ and $c = a^{x + mxy}$, by non-degeneracy. Both directions of the reduction therefore preserve running time and success probability up to the cost of the pairing checks. Re-randomization: raising each component to a uniform $r \in \mathbb{Z}_q^*$ replaces $a$ by a uniform non-identity element and keeps the relations. The interest of the result is that LRSW is a simple interactive assumption that Lysyanskaya, Rivest, Sahai and Wolf proved to hold in the generic group model, and that the algebraic form of signatures supports efficient zero-knowledge proofs of knowledge of a signature on a committed message, extended in the paper to schemes signing blocks of messages.

Key unstated prerequisites needed before this node is ready for formalization:

- Symmetric bilinear groups of prime order, non-degeneracy, and verification of pairing-product equations.
- Existential unforgeability under adaptive chosen-message attacks over a fixed message space.
- The LRSW assumption over $\mathbb{Z}_q^*$ (no graph node currently states it).
- Re-randomization of signatures and its distributional property.

## Depends on

- [Signature scheme](../../../security-games/generic-security-games/sig-scheme.md)
- [Forger against a signature scheme](../../../security-games/generic-security-games/sig-forger.md)

## Proof depends on

- [Forger against a signature scheme](../../../security-games/generic-security-games/sig-forger.md)

## Sources

- J. Camenisch and A. Lysyanskaya, "Signature schemes and anonymous credentials from bilinear maps", Advances in Cryptology – CRYPTO 2004, LNCS 3152, 56–72, [https://doi.org/10.1007/978-3-540-28628-8_4](https://doi.org/10.1007/978-3-540-28628-8_4) (§3.1, the LRSW assumption; §4, scheme A with its verification equations, the theorem relating its security to LRSW, and re-randomization).
