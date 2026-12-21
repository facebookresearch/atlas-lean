# Products of semimodules

Let $R$ be a semiring and let $M_i$ be an $R$-semimodule for every index $i$ in a type $I$. The product consists of all families $x=(x_i)_{i\in I}$ with $x_i\in M_i$. It is an $R$-semimodule with zero, addition and scalar multiplication defined coordinatewise; in particular, $(rx)_i=r x_i$ for every $r\in R$.

## Idea

For a copy of the natural numbers at every natural-number index, the constant family of ones belongs to the product. It does not belong to the direct sum: it has infinitely many nonzero coordinates.

## Statements

- [Products of semimodules — definition](statement.md) (`Pi.module`)

## In Mathlib

- [The binary product uses the two component actions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Prod.lean#L24 "Prod.instModule")
