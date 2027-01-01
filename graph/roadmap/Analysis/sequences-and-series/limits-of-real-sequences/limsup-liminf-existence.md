# Existence of the limit superior and limit inferior

For any [bounded](bounded.md) [real sequence](real-sequence.md) $(x_n)_{n\ge1}$, let $a_n \coloneqq \sup\{x_k : k \ge n\}$ and $b_n \coloneqq \inf\{x_k : k \ge n\}$ denote its tail [suprema](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md) and [infima](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md) over positive integers $k \ge n$. Then $(a_n)_{n\ge1}$ and $(b_n)_{n\ge1}$ are both bounded real sequences with

$$
a_{n+1} \le a_n, \qquad b_n \le b_{n+1}
$$

for all positive integers $n$; consequently, the [limit superior and limit inferior](limsup-liminf.md) $\limsup_{n\to\infty} x_n$ and $\liminf_{n\to\infty} x_n$ exist as real numbers.

## Depends on

- [Real sequences](real-sequence.md)
- [Bounded real sequences](bounded.md)
- [Convergence to a real limit](limit.md)
- [Limit superior and limit inferior of a bounded real sequence](limsup-liminf.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Greatest lower bound of a subset](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)

## Proof depends on

- [Existence of suprema in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-supremum-existence.md)
- [Existence of infima in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-infimum-existence.md)
- [Least upper bounds under inclusion](least-upper-bounds-under-inclusion.md) — the inequalities $a_{n+1}\le a_n$.
- [Greatest lower bounds under inclusion](greatest-lower-bounds-under-inclusion.md) — the inequalities $b_n\le b_{n+1}$.
- [Convergence criterion for monotone real sequences](monotone-convergence.md)

## Expansion

- A common bound for $|a_n|$ and $|b_n|$ in terms of a uniform bound for $|x_k|$.

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3 (15 May 2026; PDF SHA-256 `9c204ae1f1ee1641fa604a6456c0d13db4390db44633ee2df9c9d97b5486b7a6`), §2.3, Proposition 2.3.2(i), pp. 73–74.
