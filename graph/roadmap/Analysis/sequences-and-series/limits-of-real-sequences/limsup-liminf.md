# Limit superior and limit inferior of a bounded real sequence

Let $(x_n)_{n\ge1}$ be a [bounded](bounded.md) [real sequence](real-sequence.md). For each positive integer $n$, define $a_n$ as the [supremum](../../../Order/ordered-sets/supremum.md) and $b_n$ as the [infimum](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md) of $\{x_k : k\ge n\}$,

$$
a_n \coloneqq \sup\{x_k : k\ge n\}, \qquad
b_n \coloneqq \inf\{x_k : k\ge n\},
$$

where $k$ ranges over the positive integers. If the respective [limits](limit.md) exist, define the limit superior and limit inferior by

$$
\limsup_{n\to\infty}x_n \coloneqq \lim_{n\to\infty}a_n, \qquad
\liminf_{n\to\infty}x_n \coloneqq \lim_{n\to\infty}b_n.
$$

## Depends on

- [Real sequences](real-sequence.md)
- [Bounded real sequences](bounded.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/supremum.md)
- [Greatest lower bound of a subset](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)
- [Convergence to a real limit](limit.md)

## Proof depends on

None.

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §2.3, Definition 2.3.1.
