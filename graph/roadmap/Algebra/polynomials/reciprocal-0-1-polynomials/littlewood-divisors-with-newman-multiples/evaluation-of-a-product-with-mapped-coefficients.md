# Evaluating a product after mapping coefficients

Let $R$ be a semiring with identity and $S$ a commutative semiring with identity. Let $f:R\to S$ be a unital semiring homomorphism. For $x\in S$ write $E_x(P)$ for the value at $x$ after applying $f$ to every coefficient of $P\in R[X]$. For all $P,Q\in R[X]$,

$$
E_x(PQ)=E_x(P)E_x(Q).
$$

The semiring $R$ need not be commutative.

## Sources

- Mathlib: [Polynomial.eval₂_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L200 "Polynomial.eval₂_mul").
