# Randomized counter (CTR) mode

Let $N > 0$, let the key space $K$ be finite and nonempty, let $Y$ be an additive commutative group of blocks, and let $F \colon K \times \mathbb{Z}/N \to Y$ be a keyed function, typically a PRF. *Randomized counter mode* on messages of $\ell$ blocks draws a key $k$ uniformly from $K$. To encrypt $m = m_1 \| \cdots \| m_\ell \in Y^\ell$ it chooses a uniform counter $x \in \mathbb{Z}/N$ and outputs

$$
x \,\|\, \bigl(m_1 + F(k, x)\bigr) \,\|\, \bigl(m_2 + F(k, x + 1)\bigr) \,\|\, \cdots \,\|\, \bigl(m_\ell + F(k, x + \ell - 1)\bigr),
$$

the [counter-mode encryption](../modes-of-operation-counter-mode-and-cbc/ctr-encrypt.md) of $m$ with initial counter $x$. It decrypts $(x, c)$ by subtracting the same keystream $F(k, x), \dots, F(k, x + \ell - 1)$ from $c$, so decryption never fails.

For a PRF $F \colon K \times \{0, \dots, 2^b - 1\} \to \{0,1\}^b$, taking the blocks $\{0,1\}^b$ under bitwise exclusive or and $N = 2^b$ gives the mode on $\ell$-block messages with $b$-bit blocks, whose ciphertext is $x \,\|\, (m_1 \oplus F(k, x)) \| \cdots \| (m_\ell \oplus F(k, x + \ell - 1 \bmod 2^b))$.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf>: Section 5.4.2, p. 189 (randomized counter mode for a PRF defined over $(K, \{0, \dots, N - 1\}, \{0,1\}^n)$, with a uniform starting point $x$ and inputs $x + j \bmod N$).
- J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, Section 3.6.2 (counter mode, the construction the declaration follows).
