# Moving a power of the skew variable past a polynomial

Let $R$ be a unital semiring and let $\sigma:R\to R$ be a unital semiring endomorphism. In $R[X;\sigma]$ coefficients are written on the left, and $Xr=\sigma(r)X$. For $n\ge0$ and $f=\sum_j a_j X^j$, one has

$$
X^n f=\left(\sum_{j\in\operatorname{supp}(f)}\sigma^n(a_j)X^j\right)X^n.
$$

The exponent $n$ does not act on the indices $j$; the iterate of $\sigma$ acts on their coefficients.

## Sources

- Heide Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), survey, arXiv:1902.03516v2 (4 March 2019), §2, equation (2.1) and the convention for moving coefficients, p. 3, for a field automorphism; the identity for an arbitrary semiring endomorphism is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [SkewPolynomial.X_pow_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/SkewPolynomial/Basic.lean#L311 "SkewPolynomial.X_pow_mul").
