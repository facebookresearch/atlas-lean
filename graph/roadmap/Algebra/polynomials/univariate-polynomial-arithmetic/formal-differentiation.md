# Formal differentiation of a polynomial

Let $R$ be a semiring with identity. The formal derivative is the $R$-linear map $R[X]\to R[X]$ defined by

$$
\left(\sum_{j\ge 0}a_j X^j\right)'=\sum_{j\ge 1} (a_j\cdot j) X^{j-1}.
$$

Only finitely many coefficients are nonzero. The factor $j$ on the right denotes the image of the natural number in $R$.

## Sources

- Mathlib, [`Polynomial.derivative`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L47-L54), with [`Polynomial.derivative_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L56-L57). See also [`Polynomial.sum_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L751-L753) and [`Polynomial.mem_support_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L532-L534).
