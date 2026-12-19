# CBC mode with a random initial value

Let the key space $K$ and the block space $X$ be finite and nonempty, let $X$ be an additive commutative group (for bit strings, $+$ is $\oplus$), and let $E$ be a [block cipher](../modes-of-operation-counter-mode-and-cbc/block-cipher.md) on $X$ with keys in $K$, a family of permutations $E_k$ of $X$. *Randomized CBC* with $\ell$-block messages is the [private-key encryption scheme](../../security-games/generic-security-games/symm-enc-scheme.md) that draws a key $k$ uniformly from $K$ and [encrypts](../modes-of-operation-counter-mode-and-cbc/cbc-encrypt.md) $m_1, \dots, m_\ell$ by choosing a uniform $c_0 \in X$ and setting $c_j = E_k(c_{j-1} + m_j)$; the ciphertext is $(c_0, (c_1, \dots, c_\ell))$. [Decryption](../modes-of-operation-counter-mode-and-cbc/cbc-decrypt.md) computes $m_j = E_k^{-1}(c_j) - c_{j-1}$ and never fails.

## Related topics

- [Block cipher (uniform family)](../block-ciphers-and-strong-prps/block-cipher.md): the asymptotic notion, a polynomial-time family of keyed permutations of $\{0,1\}^{b(n)}$ with keys in $\{0,1\}^{\kappa(n)}$.

## Sources

- J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, Section 3.6.2 (CBC mode, here over an additive group of blocks).
- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
- M. Bellare, A. Desai, E. Jokipii and P. Rogaway, "A Concrete Security Treatment of Symmetric Encryption", Proceedings of the 38th Annual IEEE Symposium on Foundations of Computer Science (FOCS), 1997.
