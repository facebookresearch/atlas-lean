# Differential objects in a category with shifts

Let $C$ be a category with zero morphisms and shifts indexed by an additive monoid with a specified element $1$. Write $X[1]$ for the shift of $X$ by that element and $d[1]$ for the shifted arrow. A differential object consists of $X$ and a map $d:X\to X[1]$ such that $d[1]\circ d=0$.

## Idea

The second arrow must be shifted: the target of $d$ is not $X$. For graded objects this one equation can encode the square-zero condition in every degree.

## Statements

- [Differential objects in a category with shifts — definition](statement.md) (`CategoryTheory.DifferentialObject`)

## In Mathlib

- [Collect the components of a complex differential into one map of shifted graded objects (`HomologicalComplex.homologicalComplexToDGO`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DifferentialObject.lean#L104 "HomologicalComplex.homologicalComplexToDGO")
