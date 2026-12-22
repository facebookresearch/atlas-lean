# Evaluating a reflected polynomial at an inverse

Let $R$ be a semiring with identity, $S$ a commutative semiring with identity and $\varphi:R\to S$ a unital semiring homomorphism. Let $x\in S$ have a specified multiplicative inverse $x^{-1}$. Write $P_\varphi$ for a polynomial $P\in R[X]$ with $\varphi$ applied to its coefficients. Let $L$ be a nonnegative integer at least the degree of $P$, assigning degree zero to the zero polynomial.

Write $Q$ for the polynomial obtained by reversing the coefficient list of $P$ from index zero through $L$, padding with zeros. Then

$$
Q_\varphi(x^{-1})\,x^L=P_\varphi(x).
$$

## Sources

- Mathlib: [Polynomial.eval₂_reflect_mul_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L189 "Polynomial.eval₂_reflect_mul_pow").
