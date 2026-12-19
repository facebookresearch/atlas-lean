# Conformality at a point

Let $X,Y$ be real normed spaces. A map $f:X→Y$ is conformal at $x$ when it has a Fréchet derivative at $x$ of the form $cI$, where $c$ is a nonzero real scalar and $I:X→Y$ is a linear isometry.

## Idea

To first order, the map multiplies all lengths by the same factor. The isometry need not preserve orientation or map onto the target.

## Statements

- [A conformal differential](a-conformal-differential.md) (`ConformalAt`)

## In Mathlib

- [Testing a known derivative by the inner products it scales](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Conformal/InnerProduct.lean#L40 "conformalAt_iff") (`Conformal/InnerProduct`)
