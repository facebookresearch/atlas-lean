# Shifts on a right derived functor

Suppose $L:C\to H$ localizes a class $W$ of arrows of $C$, $F:C\to D$, and $R:H\to D$ is right derived from $F$ along $L$ with comparison $F\to R L$. If the categories have shifts by an additive group, $W$ is compatible with them and $L,F$ commute with them, then $R$ carries coherent isomorphisms commuting with those shifts.

## Idea

Shifting before deriving and shifting the result give two derived extensions. Their common universal property produces the comparison isomorphism.

## Statements

- [Shifts on a right derived functor](statement.md) (`CategoryTheory.Functor.IsRightDerivedFunctor.commShift`)

## In Mathlib

- [The composition comparison for right derived functors commutes with shifts when the input comparisons do](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Derived/RightDerivedCompositionCommShift.lean#L61 "CategoryTheory.Functor.instCommShiftNatTransOfIsRightDerivedFunctorComp").
