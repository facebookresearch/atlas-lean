# Second quotients of nonzero polynomial coefficients

Let $P(z)=\sum_{j=0}^{m}a_jz^j$ be a complex polynomial of degree $m\ge2$, with every coefficient $a_0,\ldots,a_m$ nonzero. Its second quotients are the $m-1$ numbers

$$q_k(P)=\frac{a_{k-1}^{\,2}}{a_{k-2}a_k},\qquad 2\le k\le m.$$

The quotient itself can be complex. Bounds on these numbers below are bounds on their absolute values, not on their real parts.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None; this is a definition.

## Expansion

Use the consecutive triple of coefficients with middle index $k-1$. The hypothesis applies to every coefficient, including those between the nonzero constant and leading terms.

## Related results

- [Radius of convergence from consecutive coefficient ratios](https://github.com/facebookresearch/atlas-lean/blob/ae0e5e2c207ccce3867af825281c7986eba8cf31/graph/roadmap/Analysis/sequences-and-series/power-series/radius-of-convergence-from-consecutive-coefficient-ratios.md)

## Sources

- K. Bielenova, H. Nazarenko and A. Vishnyakova, [*A sufficient condition for a complex polynomial to have only simple zeros and an analog of Hutchinson’s theorem for real polynomials*](https://arxiv.org/pdf/2207.08108v1), Math. Inequal. Appl. 26 (2023), 69–82; arXiv:2207.08108v1, §1, (1), p. 1, restricted here to polynomials.
