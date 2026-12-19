# A factor for the difference of two polynomial values

Let $R$ be a commutative ring, $f\in R[X]$ and $x,y\in R$. The evaluation-difference construction supplies a scalar $z\in R$ together with the identity $f(x)-f(y)=z(x-y)$. It does not require $x-y$ to be invertible or even nonzero, and does not assert uniqueness of $z$.

## Idea

For $f=X^2$ the choice $z=x+y$ works even in a ring with zero divisors. Factoring each monomial difference before adding the results avoids any need to divide by $x-y$.

Source: Mathlib, [`Polynomial.evalSubFactor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Identities.lean#L107 "Polynomial.evalSubFactor").

## Statements

- [A factor for the difference of two polynomial values](statement.md)
