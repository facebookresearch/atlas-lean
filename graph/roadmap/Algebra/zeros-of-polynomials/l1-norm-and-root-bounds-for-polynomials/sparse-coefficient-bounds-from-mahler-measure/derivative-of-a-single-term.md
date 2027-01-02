# Formal derivative of a coefficient times a power

Let $R$ be a semiring with identity, $a\in R$ and $r\ge0$ an integer. In $R[X]$ the formal derivative satisfies

$$
(aX^r)'=a(r\cdot1_R)X^{\max\{r-1,0\}}.
$$

The formula includes $r=0$ and does not require commutativity of $R$.

## Sources

- Mathlib: [Polynomial.derivative_C_mul_X_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L93 "Polynomial.derivative_C_mul_X_pow").
