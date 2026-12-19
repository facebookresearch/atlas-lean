# Coefficients of a finite sum of polynomials

Let $A$ be a semiring with identity, not necessarily commutative. Let $s$ be a finite subset of a set $J$ and let $f:J\to A[X]$. Write $[X^n]p$ for the coefficient of $X^n$ in $p$, with zero for a missing coefficient. For every integer $n\ge 0$,

$$
[X^n]\left(\sum_{i\in s} f(i)\right)=\sum_{i\in s}[X^n]f(i).
$$

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Polynomial.finsetSum_coeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Coeff.lean#L79-L81).
