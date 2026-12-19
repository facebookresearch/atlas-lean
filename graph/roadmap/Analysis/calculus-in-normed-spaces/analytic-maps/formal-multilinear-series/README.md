# Formal multilinear series

Let $E,F$ be topological modules over a semiring $K$, with commutative addition, continuous addition and continuous multiplication by each fixed scalar. A formal multilinear series from $E$ to $F$ is a family indexed by natural numbers $n$, whose term of degree $n$ is a continuous $K$-multilinear map from $n$ copies of $E$ to $F$.

## Idea

No evaluation or convergence is required. Substituting the same vector in every slot is a later step that turns a coefficient into a homogeneous expression.

## Statements

- [A coefficient in each multilinear degree](a-coefficient-in-each-multilinear-degree.md) (`FormalMultilinearSeries`)

## In Mathlib

- [Building each multilinear coefficient from a scalar times multiplication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/OfScalars.lean#L38 "FormalMultilinearSeries.ofScalars") (`Analytic/OfScalars`)
