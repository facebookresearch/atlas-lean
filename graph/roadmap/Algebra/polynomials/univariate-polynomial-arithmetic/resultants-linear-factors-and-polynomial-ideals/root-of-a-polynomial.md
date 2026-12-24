# Root of a polynomial

Let $R$ be a semiring with identity, not necessarily commutative, and let $p=\sum_i c_iX^i$ be a [polynomial](../polynomial-ring.md) in $R[X]$. An element $a\in R$ is a *root* of $p$ if its evaluation satisfies

$$
p(a)=\sum_i c_i a^i=0.
$$

The coefficients multiply the powers of $a$ on the left. For the zero polynomial every $a\in R$ is a root.

## Sources

- Pinned Mathlib: [Polynomial.IsRoot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L352 "Polynomial.IsRoot"), [Polynomial.eval_eq_sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L255 "Polynomial.eval_eq_sum") and [Polynomial.eval_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L302 "Polynomial.eval_zero").
