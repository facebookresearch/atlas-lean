# Multiplication of skew monomials

Let $R$ be a unital semiring and let $\sigma:R\to R$ be a unital semiring endomorphism. In $R[X;\sigma]$ coefficients are written on the left, and $Xr=\sigma(r)X$. For $r,s\in R$ and nonnegative integers $i,j$,

$$
(rX^i)(sX^j)=r\,\sigma^i(s)X^{i+j},
$$

where $\sigma^i$ denotes iteration and $\sigma^0$ is the identity. The order of the two coefficients in the product on the right is part of the formula.

## Sources

- Heide Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), survey, arXiv:1902.03516v2 (4 March 2019), §2, Definition 2.1 and its displayed multiplication formula, p. 3, for a field automorphism. The pinned theorem allows a semiring endomorphism.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [SkewPolynomial.monomial_mul_monomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/SkewPolynomial/Basic.lean#L233 "SkewPolynomial.monomial_mul_monomial").
