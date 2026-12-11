# Reading cyclic resultants from the roots

Let $f\in\mathbb C[X]$ be nonzero with leading coefficient $a$ and degree $d$. List its roots as $\alpha_1,\ldots,\alpha_d$, repeating each according to its multiplicity. For every integer $m\ge1$,

$$r_m(f)=a^m\prod_{j=1}^d(\alpha_j^m-1).$$

In particular, every term of the cyclic resultant sequence is nonzero exactly when no root of $f$ is a root of unity. A zero root is allowed: it contributes $-1$, not zero, to the product for any positive index.

## Depends on

- [The cyclic resultant sequence of a polynomial](cyclic-sequence.md)

## Proof depends on

The proof uses the ordinary evaluation-at-roots formula for the resultant, with the roots counted with multiplicity.

## Expansion

Use the resultant evaluation formula on $X^m-1$ with the root multiset and leading coefficient of Hillar, (3.2), p. 10.

## Related results

- [Evaluation at the roots of a split polynomial computes the resultant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-product-of-evaluations.md)

## Sources

- Christopher J. Hillar, [*Cyclic Resultants*](https://arxiv.org/pdf/math/0401220v3), J. Symbolic Comput. 39 (2005), 653–669; arXiv:math/0401220v3, §3, (3.2), p. 10; §1, immediately before Theorem 1.1, p. 1, for the nonvanishing condition.
