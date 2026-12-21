# Limit superior and limit inferior of a bounded real sequence

Given a [bounded](bounded.md) [real sequence](real-sequence.md) $(x_n)_{n\ge1}$, form for each positive integer $n$ the tail [supremum](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md) and [infimum](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)

$$
a_n \coloneqq \sup\{x_k : k \ge n\}, \qquad b_n \coloneqq \inf\{x_k : k \ge n\},
$$

where $k$ ranges over positive integers. Whenever the corresponding [limits](limit.md) exist, the *limit superior* and *limit inferior* of $(x_n)_{n\ge1}$ are defined by

$$
\limsup_{n\to\infty} x_n \coloneqq \lim_{n\to\infty} a_n, \qquad \liminf_{n\to\infty} x_n \coloneqq \lim_{n\to\infty} b_n.
$$

## Depends on

- [Real sequences](real-sequence.md)
- [Bounded real sequences](bounded.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Greatest lower bound of a subset](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)
- [Convergence to a real limit](limit.md)

## Proof depends on

None.

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3 (15 May 2026; PDF SHA-256 `9c204ae1f1ee1641fa604a6456c0d13db4390db44633ee2df9c9d97b5486b7a6`), §2.3, Definition 2.3.1, p. 73.
