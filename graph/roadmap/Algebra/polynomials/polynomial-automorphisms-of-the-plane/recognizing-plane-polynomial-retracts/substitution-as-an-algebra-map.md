# Polynomial substitution as an algebra homomorphism

Let $R$ and $S$ be commutative semirings with identity, with $S$ an $R$-algebra. For a set $I$ and a family $a:I\to S$, **evaluation at $a$** is the $R$-algebra homomorphism

$$
\operatorname{ev}_a:R[X_i\mid i\in I]\longrightarrow S
$$

that substitutes $a(i)$ for each $X_i$ and applies the structure map $R\to S$ to the coefficients. The set $I$ need not be finite.

## Sources

- Mathlib: [MvPolynomial.aeval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L571 "MvPolynomial.aeval").
- Mathlib: [MvPolynomial.aeval_X](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L589 "MvPolynomial.aeval_X") for the value on a variable.
