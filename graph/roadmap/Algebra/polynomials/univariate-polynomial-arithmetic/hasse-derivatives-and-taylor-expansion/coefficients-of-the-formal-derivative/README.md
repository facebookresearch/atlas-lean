# Coefficients of the formal derivative

Let $p$ be a polynomial over a semiring $R$, and write $a_k$ for its coefficient of $X^k$ (zero beyond its support). For each $n\in\mathbb N$, the coefficient of $X^n$ in the formal derivative of $p$ is $a_{n+1}$ multiplied on the right by $n+1$, interpreted in $R$. No subtraction or division in $R$ is required.

## Idea

Only one exponent can contribute: the monomial of degree $n+1$ drops to degree $n$. Its coefficient can nevertheless disappear; in characteristic two the degree-one coefficient contributed by $X^2$ is zero.

Source: Mathlib, [`Polynomial.coeff_derivative`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Derivative.lean#L59 "Polynomial.coeff_derivative").

## Statements

- [Coefficients of the formal derivative](statement.md)
