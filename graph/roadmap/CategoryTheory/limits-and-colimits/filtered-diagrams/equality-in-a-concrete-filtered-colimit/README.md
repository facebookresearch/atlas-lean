# Equality in a concrete filtered colimit

Let $J$ be filtered or empty and let $C$ be a concrete category whose forgetful functor preserves $J$-shaped colimits. Let $F:J\to C$ have a colimit. Elements $x\in F(i)$ and $y\in F(j)$ have the same image in the underlying type of the colimit exactly when there are arrows $a:i\to k$ and $b:j\to k$ with $F(a)(x)=F(b)(y)$.

## Idea

At one stage take a two-element set and at the next take a singleton. The two elements already determine the same colimit element: the map to the singleton witnesses their equality without having to inspect the rest of the sequence.

## Statements

- [A common-stage equality test](a-common-stage-equality-test.md) — `CategoryTheory.Limits.colimit_eq_iff`.

## In Mathlib

- [Vanishing of a representative in a module colimit — `CategoryTheory.Limits.Concrete.colimit_rep_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/ConcreteCategory/WithAlgebraicStructures.lean#L47 "CategoryTheory.Limits.Concrete.colimit_rep_eq_zero")
