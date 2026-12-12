# Scaling a monic linear factor

Let $R$ be a unital ring, not necessarily commutative. For any $a,s\in R$, the polynomial $X-a$ transforms under root scaling by $s$ as follows:

$$S_s(X-a)=X-a s.$$

Here $a$ and $as$ are viewed as constant polynomials via $R\to R[X]$. The factors in $as$ occur in this order; no inverse of $s$ is assumed.

## Sources

- Jacob Campbell, Rafael Morales and Daniel Perales, [*Even Hypergeometric Polynomials and Finite Free Commutators*](https://arxiv.org/pdf/2502.00254v1), arXiv:2502.00254v1 (2025), §2.1, Notations 2.1–2.2, pp. 3–4, for the degree-one case of nonzero dilation with complex coefficients. The formula here retains the order of multiplication for ring coefficients.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.X_sub_C_scaleRoots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ScaleRoots.lean#L325 "Polynomial.X_sub_C_scaleRoots").
