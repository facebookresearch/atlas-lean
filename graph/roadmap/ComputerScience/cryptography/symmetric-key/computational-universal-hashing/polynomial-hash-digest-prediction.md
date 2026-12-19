# One revealed polynomial-hash digest predicts another

Let $H_k(m_1, \dots, m_v) = k^{v+1} + m_1 k^{v} + \cdots + m_v k$ be the [variable-length polynomial hash](../universal-hash-macs/carter-wegman-macs/xpoly-hash.md) over a finite commutative ring $F$ (for instance a finite field), on messages of length at most $\ell$ with $\ell \ge 1$; the leading monomial $k^{v+1}$ makes the empty message hash to $k$. An adversary that queries the empty message, obtaining $t = k$, and then predicts the digest $t^2$ of the one-block message $(0)$ wins with probability $1$, for every key.

## Remarks

Over a finite field, $H$ on messages of length at most $\ell$ [is difference unpredictable](../universal-hash-macs/carter-wegman-macs/xpoly-hash-is-difference-unpredictable.md), with bound $(\ell + 1)/|F|$, and [adding a uniform offset](pairwise-unpredictable-from-difference-universal.md) to a difference-universal hash makes it pairwise unpredictable.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Exercise 7.29.
