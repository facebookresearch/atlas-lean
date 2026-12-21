# The field predicate for a semiring

For a semiring $R$, the predicate `IsField` means that there exist distinct $x,y\in R$, that $ab=ba$ for all $a,b\in R$, and that for every nonzero $a\in R$ some $b\in R$ satisfies $ab=1$. It asks for existence, not a chosen inverse operation; additive inverses are not part of this semiring predicate.

## Idea

The natural numbers fail the last test at $2$: no natural number multiplied by $2$ is $1$. Nontriviality and commutativity alone do not suffice.

## Statements

- [The field predicate for a semiring](statement.md) — `IsField`.

## In Mathlib

- [The field predicate transfers in both directions along a multiplicative equivalence of semirings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Equiv.lean#L38 "MulEquiv.isField_congr")
