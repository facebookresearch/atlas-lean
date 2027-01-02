# Coprime polynomials have no common zero in a nontrivial algebra

Let $R$ be a commutative semiring and $S$ a nontrivial semiring with an $R$-algebra structure. Suppose $p,q\in R[X]$ are coprime, meaning that $ap+bq=1$ for some $a,b\in R[X]$. Then for every $s\in S$,

$$p(s)\ne 0\quad\text{or}\quad q(s)\ne 0,$$

where the coefficients are mapped into $S$ by the algebra map before evaluation.

## Sources

- [Mathlib, `Polynomial.aeval_ne_zero_of_isCoprime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/RingDivision.lean#L286 "Polynomial.aeval_ne_zero_of_isCoprime").
