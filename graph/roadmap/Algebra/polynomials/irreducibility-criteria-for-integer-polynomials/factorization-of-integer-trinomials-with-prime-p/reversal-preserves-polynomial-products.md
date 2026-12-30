# Reversal preserves polynomial products

Let $R$ be a semiring with identity and no zero divisors. Multiplication in $R$ need not be commutative. For a nonzero polynomial $h=\sum_{i=0}^d a_i X^i$ of degree $d$ in $R[X]$, define its reversal by $h^\ast=\sum_{i=0}^d a_i X^{d-i}$, and put $0^\ast=0$.

For all $f,g\in R[X]$,

$$
(fg)^\ast=f^\ast g^\ast.
$$

## Sources

- Mathlib, [`Polynomial.reverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L216 "Polynomial.reverse") and [`Polynomial.reverse_mul_of_domain`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L275 "Polynomial.reverse_mul_of_domain").
