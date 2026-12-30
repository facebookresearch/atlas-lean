# A factor reversal preserves cyclic resultants

Let $f,g\in\mathbb C[X]$ be nonzero polynomials, neither of which vanishes at a root of unity. Suppose that $u,v\in\mathbb C[X]$ and nonnegative integers $\ell_1,\ell_2$ satisfy $u(0)\ne 0$ and $\deg u\equiv\ell_2-\ell_1\pmod 2$, and that

$$
g=X^{\ell_2}vu,
\qquad f=(-1)^{\ell_2-\ell_1}X^{\ell_1}v\operatorname{rev}(u).
$$

Here $\operatorname{rev}(u)(X)=X^{\deg u}u(X^{-1})$ is ordinary coefficient reversal. The sign uses the integer difference of the exponents, or equivalently the parity of $\deg u$. There is no requirement that $v(0)\ne 0$ or that $f$ and $g$ have equal degree.

Then the cyclic resultants agree at every positive integer index $m$:

$$
\operatorname{Res}(f,X^m-1)=\operatorname{Res}(g,X^m-1).
$$

## Depends on

- [The cyclic resultant sequence of a polynomial](cyclic-sequence.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)

## Proof depends on

- [Reading cyclic resultants from the roots](root-product.md) for the leading coefficient and the contributions of the nonzero roots, counted with multiplicity.
- [How a zero root changes every cyclic resultant](zero-roots.md) for the signs attached to the powers of $X$.
- [Reversal preserves polynomial products](../../../irreducibility-criteria-for-integer-polynomials/factorization-of-integer-trinomials-with-prime-p/reversal-preserves-polynomial-products.md) for reversing the linear factors of $u$.

## Related results

- [The converse: equal cyclic resultants force a factor reversal](equal-resultants-force-reversal.md)

## Sources

- Christopher J. Hillar, [*Cyclic Resultants*](https://arxiv.org/pdf/math/0401220v3), J. Symbolic Comput. 39 (2005), 653–669; arXiv:math/0401220v3, §1, Theorem 1.1 and the paragraph after Remark 1.2, p. 1; §4, proof of Theorem 1.1, pp. 12–13 (not read; unverified).
- Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: `Polynomial.resultant_mul_left`, `Polynomial.resultant_C_mul_left` and `Polynomial.resultant_X_pow_left` for products, scalar factors and powers of the variable in the first argument.
