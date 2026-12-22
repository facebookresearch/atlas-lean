# Extracting a square with squarefree remainder

Let $M$ be a commutative monoid with zero and unique factorization. For each $x\in M$ there are elements $e,d\in M$ such that

$$x=e^2d$$

and $d$ is squarefree: if $a^2\mid d$, then $a$ is a unit. This is an existence statement for every $x$, including zero; it does not specify a choice of $e$ or $d$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [exists_sq_mul_squarefree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Squarefree/Basic.lean#L279 "exists_sq_mul_squarefree").
