# The twisted convolution product of skew polynomials

Let $R$ be a unital semiring and let $\sigma:R\to R$ be a unital semiring endomorphism. In $R[X;\sigma]$ coefficients are written on the left, and $Xr=\sigma(r)X$. For $f=\sum_i a_iX^i$ and $g=\sum_j b_jX^j$, their product is the finite sum

$$
fg=\sum_{i\in\operatorname{supp}(f)}\ \sum_{j\in\operatorname{supp}(g)} a_i\,\sigma^i(b_j)X^{i+j}.
$$

Here the support consists of the indices with nonzero coefficient. The iterate applied to $b_j$ is determined by the degree from the **left** factor.

## Sources

- Heide Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), survey, arXiv:1902.03516v2 (4 March 2019), §2, the product of two general polynomials following Definition 2.1, p. 3; its coefficient field and automorphism are more restrictive than the pinned assumptions.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [SkewPolynomial.mul_def](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/SkewPolynomial/Basic.lean#L238 "SkewPolynomial.mul_def").
