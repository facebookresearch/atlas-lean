# Convergence criterion using the limit superior and limit inferior

A [bounded](bounded.md) [real sequence](real-sequence.md) $(x_n)_{n\ge1}$ [converges](limit.md) if and only if its [limit inferior and limit superior](limsup-liminf.md) coincide,

$$
\liminf_{n\to\infty} x_n = \limsup_{n\to\infty} x_n,
$$

in which case the common value equals the limit of the sequence:

$$
\lim_{n\to\infty} x_n = \liminf_{n\to\infty} x_n = \limsup_{n\to\infty} x_n.
$$

## Expansion

- Prove that the tail [infima](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md) and [suprema](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md) bracket the sequence, $b_n \le x_n \le a_n$ for every $n$, so that when $\liminf_{n\to\infty} x_n = \limsup_{n\to\infty} x_n = L$ both brackets converge to $L$ and the [squeeze theorem](squeeze.md) gives $\lim_{n\to\infty} x_n = L$ (Lebl, 2026, §2.3, proof of Proposition 2.3.5, p. 77).
- Prove that if $(x_n)$ converges to $x$, then the subsequence of [Subsequences attaining the limit superior and limit inferior](limsup-liminf-subsequences.md) that converges to $\limsup_{n\to\infty} x_n$ also converges to $x$ by [Limits along subsequences](subsequence-convergence.md), so $\limsup_{n\to\infty} x_n = x$ by [uniqueness of limits](unique-limit.md), and likewise $\liminf_{n\to\infty} x_n = x$ (Lebl, 2026, §2.3, proof of Proposition 2.3.5, p. 77).

## Depends on

- [Real sequences](real-sequence.md)
- [Bounded real sequences](bounded.md)
- [Convergence to a real limit](limit.md)
- [Limit superior and limit inferior of a bounded real sequence](limsup-liminf.md)

## Proof depends on

- [Existence of the limit superior and limit inferior](limsup-liminf-existence.md)
- [Squeeze theorem for limits in an order topology](squeeze.md)
- [Subsequences attaining the limit superior and limit inferior](limsup-liminf-subsequences.md)
- [Limits along subsequences](subsequence-convergence.md)
- [Uniqueness of a Hausdorff limit](unique-limit.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Greatest lower bound of a subset](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3 (15 May 2026; PDF SHA-256 `9c204ae1f1ee1641fa604a6456c0d13db4390db44633ee2df9c9d97b5486b7a6`), §2.3, Proposition 2.3.5, pp. 76–77.
