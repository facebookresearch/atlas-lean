# The factor reversal describing equality of cyclic resultants

Let $f,g\in\mathbb C[X]$ be nonzero, and suppose that neither polynomial vanishes at a root of unity. Then $r_m(f)=r_m(g)$ for **every** integer $m\ge1$ if and only if there exist $u,v\in\mathbb C[X]$, with $u(0)\ne0$, and nonnegative integers $\ell_1,\ell_2$ satisfying

$$\deg u\equiv\ell_2-\ell_1\pmod 2,$$

such that

$$g(X)=X^{\ell_2}v(X)u(X),\qquad f(X)=(-1)^{\ell_2-\ell_1}X^{\ell_1}v(X)\operatorname{rev}(u)(X).$$

Here $\operatorname{rev}(u)(X)=X^{\deg u}u(X^{-1})$ is ordinary coefficient reversal. The sign also equals $(-1)^{\deg u}$ by the parity condition. No equality of the total degrees of $f$ and $g$ is required.

## Depends on

- [The cyclic resultant sequence of a polynomial](cyclic-sequence.md)
- [Reading cyclic resultants from the roots](root-product.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)

## Proof depends on

- [Matching nonzero roots when cyclic resultants agree](matching-roots.md)
- [How a zero root changes every cyclic resultant](zero-roots.md)
- [Reading cyclic resultants from the roots](root-product.md)

## Expansion

Formalize the assembly of the reversed factor and the converse product computation in Hillar’s proof of Theorem 1.1, p. 13.

## Related results

- [Reversing the coefficients of a polynomial](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/coefficient-reversal.md)

## Sources

- Christopher J. Hillar, [*Cyclic Resultants*](https://arxiv.org/pdf/math/0401220v3), J. Symbolic Comput. 39 (2005), 653–669; arXiv:math/0401220v3, §1, Theorem 1.1 and the paragraph after Remark 1.2, p. 1; §4, proof of Theorem 1.1, pp. 12–13.
