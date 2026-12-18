# Degree of a polynomial with zero assigned minus infinity

Let $R$ be a semiring with identity. The degree of $p\in R[X]$ is the maximum of the finite set of exponents with nonzero coefficient. It takes values in $\mathbb N\cup\{-\infty\}$, with $-\infty$ below all natural numbers and the maximum of the empty set defined to be $-\infty$. Thus $\deg 0=-\infty$.

## Sources

- Mathlib, [`Polynomial.degree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L44-L48), [`Finset.max`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Max.lean#L37-L38) with [`Finset.max_empty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Max.lean#L48-L50), [`Polynomial.mem_support_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L532-L534) and [`Polynomial.degree_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L76-L77).
