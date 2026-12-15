# Existence of the limit superior and limit inferior

Let $(x_n)_{n\ge1}$ be a bounded real sequence, and, for each positive integer $n$, put

$$
a_n \coloneqq \sup\{x_k : k\ge n\}, \qquad
b_n \coloneqq \inf\{x_k : k\ge n\},
$$

where $k$ ranges over the positive integers. The sequences $(a_n)_{n\ge1}$ and $(b_n)_{n\ge1}$ are bounded and satisfy

$$
a_{n+1}\le a_n, \qquad b_n\le b_{n+1}
$$

for every positive integer $n$. In particular, $\limsup_{n\to\infty}x_n$ and $\liminf_{n\to\infty}x_n$ exist in $\mathbb R$.

## Depends on

- [Real sequences](real-sequence.md)
- [Bounded real sequences](bounded.md)
- [Tails of a real sequence](tail.md)
- [Convergence to a real limit](limit.md)
- [Limit superior and limit inferior of a bounded real sequence](limsup-liminf.md)
- [Existence of suprema in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-supremum-existence.md)
- [Existence of infima in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-infimum-existence.md)

## Proof depends on

- [Existence of suprema in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-supremum-existence.md)
- [Existence of infima in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-infimum-existence.md)
- [Convergence criterion for monotone real sequences](monotone-convergence.md)
- Monotonicity of the sequence of infima of tails (Lebl, §2.3, Proposition 2.3.2, proof; exercise).
- Boundedness of both auxiliary sequences (Lebl, §2.3, Proposition 2.3.2, proof; exercise).

## Expansion

Prove that $b_n\le b_{n+1}$ for every positive integer $n$.

Prove that $(a_n)_{n\ge1}$ and $(b_n)_{n\ge1}$ are bounded.

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §2.3, Proposition 2.3.2(i).
