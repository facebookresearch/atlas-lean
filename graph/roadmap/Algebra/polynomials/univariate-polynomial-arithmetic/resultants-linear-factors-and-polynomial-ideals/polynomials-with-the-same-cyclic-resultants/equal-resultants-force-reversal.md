# Equal cyclic resultants force a factor reversal

Let $f,g\in\mathbb C[X]$ be nonzero polynomials, neither of which vanishes at a root of unity. Suppose that for every integer $m\ge 1$ their cyclic resultants agree:

$$
\operatorname{Res}(f,X^m-1)=\operatorname{Res}(g,X^m-1).
$$

Then there are $u,v\in\mathbb C[X]$ with $u(0)\ne 0$ and nonnegative integers $\ell_1,\ell_2$ such that

$$
\deg u\equiv\ell_2-\ell_1\pmod 2,
\qquad g=X^{\ell_2}vu,
\qquad f=(-1)^{\ell_2-\ell_1}X^{\ell_1}v\operatorname{rev}(u).
$$

Here $\operatorname{rev}(u)(X)=X^{\deg u}u(X^{-1})$ reverses the coefficients without conjugating them. The difference $\ell_2-\ell_1$ is an integer and may be negative. The sign is equivalently $(-1)^{\deg u}$. The total degrees of $f$ and $g$ need not agree.

## Depends on

- [The cyclic resultant sequence of a polynomial](cyclic-sequence.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)

## Proof depends on

- [Matching nonzero roots when cyclic resultants agree](matching-roots.md) supplies the common and inverted parts of the two root lists, the parity and the leading-coefficient ratio.
- [Reversal preserves polynomial products](../../../irreducibility-criteria-for-integer-polynomials/factorization-of-integer-trinomials-with-prime-p/reversal-preserves-polynomial-products.md) for the factor formed from the inverted part.
- [The constant term of a split monic polynomial](../../../irreducibility-criteria-for-integer-polynomials/factorization-of-integer-trinomials-with-prime-p/constant-term-of-a-split-monic-polynomial.md) for the nonvanishing of that factor at zero.

## Related results

- [The converse: a factor reversal preserves cyclic resultants](reversal-preserves-resultants.md)

## Sources

- Christopher J. Hillar, [*Cyclic Resultants*](https://arxiv.org/pdf/math/0401220v3), J. Symbolic Comput. 39 (2005), 653–669; arXiv:math/0401220v3, §1, Theorem 1.1 and the paragraph after Remark 1.2, p. 1; §4, proof of Theorem 1.1, pp. 12–13, specifically the numbered conclusions (1)–(3) on p. 13 (not read; unverified).
- Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: `Polynomial.Splits.eq_prod_roots` for factorization with multiplicities and `Polynomial.natDegree_multiset_prod_X_sub_C_eq_card` for the degree of a product of monic linear factors.
