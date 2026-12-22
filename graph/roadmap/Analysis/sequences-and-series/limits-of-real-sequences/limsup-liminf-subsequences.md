# Subsequences attaining the limit superior and limit inferior

Every [bounded](bounded.md) [real sequence](real-sequence.md) $(x_n)_{n\ge1}$ admits two (not necessarily equal) [subsequences](subsequence.md) $(x_{n_k})_{k\ge1}$ and $(x_{m_k})_{k\ge1}$ that [converge](limit.md) respectively to its [limit superior and limit inferior](limsup-liminf.md):

$$
\lim_{k\to\infty} x_{n_k} = \limsup_{n\to\infty} x_n, \qquad \lim_{k\to\infty} x_{m_k} = \liminf_{n\to\infty} x_n.
$$

## Expansion

- Prove that, with $a_n = \sup\{x_k : k \ge n\}$, one can choose indices $n_1 = 1$ and, for $k \ge 2$, $n_k \ge n_{k-1} + 1$ with $a_{n_{k-1}+1} - x_{n_k} < 1/k$, because $a_{n_{k-1}+1}$ is the [supremum](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md) of $\{x_l : l \ge n_{k-1} + 1\}$ (Lebl, 2026, §2.3, proof of Theorem 2.3.4, pp. 75–76).
- Prove that these indices satisfy $0 \le a_{n_k} - x_{n_k} < 1/k$ for every $k \ge 2$, using $a_{n_{k-1}+1} \ge a_{n_k} \ge x_{n_k}$ (Lebl, 2026, §2.3, proof of Theorem 2.3.4, p. 76).

## Depends on

- [Real sequences](real-sequence.md)
- [Bounded real sequences](bounded.md)
- [Subsequences of a real sequence](subsequence.md)
- [Convergence to a real limit](limit.md)
- [Limit superior and limit inferior of a bounded real sequence](limsup-liminf.md)

## Proof depends on

- [Existence of the limit superior and limit inferior](limsup-liminf-existence.md)
- [Existence of suprema in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-supremum-existence.md)
- [Limits along subsequences](subsequence-convergence.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3 (15 May 2026; PDF SHA-256 `9c204ae1f1ee1641fa604a6456c0d13db4390db44633ee2df9c9d97b5486b7a6`), §2.3, Theorem 2.3.4, pp. 75–76.
