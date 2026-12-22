# Evaluating after substitution in the first variable

Let $R$ be a commutative semiring, $n\ge 0$ an integer, and $X=(X_1,\ldots,X_n)$. Take polynomials $P\in R[T,X_1,\ldots,X_n]$ and $q\in R[X_1,\ldots,X_n]$.

View $P$ as a polynomial in $T$ with coefficients in $R[X_1,\ldots,X_n]$. Substituting $q$ for $T$ gives a polynomial $P_q$ in the remaining $n$ variables. For every $x=(x_1,\ldots,x_n)\in R^n$,

$$
P_q(x)=P\bigl(q(x),x_1,\ldots,x_n\bigr).
$$

When $n=0$, the tuple is empty, $q$ is a constant and the right side is the value of the univariate polynomial $P$ at that constant.

## Sources

- Mathlib, [`MvPolynomial.eval_polynomial_eval_finSuccEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Polynomial.lean#L34-L44), with the [identification of the first variable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Equiv.lean#L600-L621) and the [images of the variables](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Equiv.lean#L637-L640).
