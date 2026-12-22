# Multiplicative indicators restrict a product

Let $S$ be a finite index set. For each $i$, let $f_i$ take values in a commutative monoid, and let $T_i$ be a subset of its domain. The multiplicative indicator of $f_i$ on $T_i$ equals $f_i$ on $T_i$ and $1$ off $T_i$. Given arguments $x_i$ for which membership $x_i\in T_i$ is decidable, the product of the indicator values at $x_i$ over $S$ equals the product of $f_i(x_i)$ over just the indices with $x_i\in T_i$. It is the choice of $1$ outside the set that lets those factors be omitted.

## Idea

Using zero outside the set instead would give a different result: a single excluded index could make the whole product zero.

## Statements

- [Multiplicative indicators restrict a product](statement.md) — `Finset.prod_mulIndicator_eq_prod_filter`.

## In Mathlib

- [Splitting a finite product according to a decidable condition — `Finset.prod_ite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Piecewise.lean#L64 "Finset.prod_ite")
- [Extending a product to a finite type using identity factors — `Fintype.prod_extend_by_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/BigOperators.lean#L58 "Fintype.prod_extend_by_one")
