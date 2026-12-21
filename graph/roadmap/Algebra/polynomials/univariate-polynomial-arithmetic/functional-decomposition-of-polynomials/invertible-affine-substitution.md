# Invertible affine substitution in a polynomial ring

Let $R$ be a commutative ring with identity and let $a,b\in R$ with a chosen multiplicative inverse $a^{-1}$ of $a$. The $R$-algebra automorphism of $R[T]$ given by affine substitution and its inverse act by

$$
P(T)\longmapsto P(aT+b),\qquad Q(T)\longmapsto Q\bigl(a^{-1}(T-b)\bigr),
$$

respectively, for $P,Q\in R[T]$.

## Sources

- Mathlib, [`Polynomial.algEquivCMulXAddC`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/AlgebraMap.lean#L356-L358), `Mathlib.Algebra.Polynomial.AlgebraMap`, revision `fc4f59e577fe`.
