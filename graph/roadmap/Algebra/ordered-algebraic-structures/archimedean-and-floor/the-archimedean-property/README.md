# The Archimedean property

A partially ordered additive commutative monoid $M$ is Archimedean if for each $x,y\in M$ with $0<y$ there is a natural number $n$ such that $x\le n\mathbin{\bullet}y$, where $n\mathbin{\bullet}y$ is the sum of $n$ copies of $y$ (zero for $n=0$).

## Idea

For example, in the rationals a step of one tenth reaches one after ten additions. The number of steps may depend on both the step and the bound.

## Statements

- [The Archimedean property](statement.md) — `Archimedean`.

## In Mathlib

- [An additive submonoid inherits the Archimedean property — `AddSubmonoidClass.instArchimedean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Archimedean/Submonoid.lean#L33 "AddSubmonoidClass.instArchimedean")
