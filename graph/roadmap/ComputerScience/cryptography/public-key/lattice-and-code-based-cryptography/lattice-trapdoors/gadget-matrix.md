# The binary gadget vector and gadget matrix

For $q = 2^w$, the binary gadget matrix over $\mathbb{Z}_q$ is the block-diagonal matrix $G = I_\ell \otimes g^{\mathsf T}$ whose diagonal blocks are the row $g^{\mathsf T} = (1, 2, 4, \dots, 2^{w-1})$ of powers of two.

Let $w, \ell \ge 0$ and $q = 2^w$, and let $g = (1, 2, 4, \dots, 2^{w-1}) \in \mathbb{Z}_q^w$ be the [binary gadget vector](../gadget-vector.md), whose entry at index $j$ (starting at $0$) is $2^j$. The *binary gadget matrix* is the Kronecker product

$$
G = I_\ell \otimes g^{\mathsf T} \in \mathbb{Z}_q^{\ell \times \ell w}
$$

of the $\ell \times \ell$ identity matrix with the row $g^{\mathsf T}$. Its columns are indexed by the pairs $(k, j)$ with $0 \le k < \ell$ (the block) and $0 \le j < w$ (the bit), and its entry in row $i$ and column $(k, j)$ is $2^j \bmod q$ if $i = k$ and $0$ otherwise. It has no columns if $\ell = 0$ or $w = 0$, and no rows if $\ell = 0$.

## Remarks

The [bit decomposition](../bit-decomp.md) $G^{-1}(u) \in \{0, 1\}^{\ell w}$ of $u \in \mathbb{Z}_q^\ell$ lists the $w$ binary digits of every coordinate of $u$, least significant first, and $G\, G^{-1}(u) = u$ ([reconstruction](../gadget-matrix-mul-vec-bit-decomp.md)). Applied columnwise it decomposes matrices, $G\, G^{-1}(U) = U$ ([columnwise reconstruction](../gadget-matrix-mul-bit-decomp.md)). Dually, $s^{\mathsf T} G = (s_i 2^j)_{i, j}$ lists the powers-of-two multiples of each coordinate of $s$ ([powers of two](../vec-mul-gadget-matrix.md)).

## Sources

- Daniele Micciancio and Chris Peikert, "Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller", Advances in Cryptology – EUROCRYPT 2012, 2012.
- Craig Gentry, Amit Sahai and Brent Waters, "Homomorphic Encryption from Learning with Errors: Conceptually-Simpler, Asymptotically-Faster, Attribute-Based", Advances in Cryptology – CRYPTO 2013, 2013.
