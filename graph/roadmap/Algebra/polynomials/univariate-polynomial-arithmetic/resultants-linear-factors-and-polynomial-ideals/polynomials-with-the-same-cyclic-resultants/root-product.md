# Reading cyclic resultants from the roots

Let $f\in\mathbb C[X]$ be nonzero with leading coefficient $a$ and degree $d$. List its roots as $\alpha_1,\ldots,\alpha_d$, repeating each according to its multiplicity. For every integer $m\ge1$,

$$r_m(f)=a^m\prod_{j=1}^d(\alpha_j^m-1).$$

In particular, every term of the cyclic resultant sequence is nonzero exactly when no root of $f$ is a root of unity. A zero root is allowed: it contributes $-1$, not zero, to the product for any positive index.

## Depends on

- [The cyclic resultant sequence of a polynomial](cyclic-sequence.md)

## Proof depends on

- [Evaluation at the roots of a split polynomial computes the resultant](../resultant-as-a-product-of-evaluations.md)

## Sources

- Christopher J. Hillar, [*Cyclic Resultants*](https://arxiv.org/pdf/math/0401220v3), J. Symbolic Comput. 39 (2005), 653–669; arXiv:math/0401220v3, §3, (3.2), p. 10; §1, immediately before Theorem 1.1, p. 1, for the nonvanishing condition.
