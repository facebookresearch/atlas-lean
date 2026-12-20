# Averages over finite sets

Let $S$ be a finite index set and let $f$ have values in a commutative additive monoid that is a module over the nonnegative rationals. Write $|S|$ for the number of indices. The average on $S$ is the scalar multiple $|S|^{-1}\mathbin{\cdot}\sum_{i\in S}f(i)$, with the reciprocal taken in the nonnegative rationals, where $0^{-1}=0$.

## Idea

Each index has weight $1/|S|$, not an equal share of the resulting sum. When $S$ is empty, the same formula gives zero because $0^{-1}=0$ in the nonnegative rationals.

## Statements

- [Averages over finite sets](statement.md) — `Finset.expect`.

## In Mathlib

- [Taking a finite average preserves pointwise inequalities — `Finset.expect_le_expect`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/BigOperators/Expect.lean#L50 "Finset.expect_le_expect")
