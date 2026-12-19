# The tensor product of graded objects

Let $I$ be an additive monoid and $C$ a monoidal category. For $I$-graded objects $X,Y$, assume that for each $n\in I$ the coproduct over all $(i,j)\in I\times I$ with $i+j=n$ exists. The degree-$n$ component of their tensor is the coproduct of $X_i\otimes Y_j$ over ordered pairs with $i+j=n$.

## Idea

A homogeneous tensor has the sum of the two input degrees. Keeping every way to obtain the same sum accounts for the coproduct rather than a single summand.

## Statements

- [The tensor product of graded objects](statement.md) (`CategoryTheory.GradedObject.Monoidal.tensorObj`)

## In Mathlib

- Lift an associator of bifunctors to reindexed graded tensors: [`CategoryTheory.GradedObject.mapBifunctorAssociator`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GradedObject/Associator.lean#L54 "CategoryTheory.GradedObject.mapBifunctorAssociator").
- Apply a curried bifunctor to the separate degrees of two graded objects: [`CategoryTheory.GradedObject.mapBifunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GradedObject/Bifunctor.lean#L38 "CategoryTheory.GradedObject.mapBifunctor").
- The braiding on the graded tensor is induced from the underlying braiding and interchange of indices: [`CategoryTheory.GradedObject.braidedCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GradedObject/Braiding.lean#L160 "CategoryTheory.GradedObject.braidedCategory").
- The corresponding trifunctor construction organizes triples of degrees: [`CategoryTheory.GradedObject.mapTrifunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GradedObject/Trifunctor.lean#L59 "CategoryTheory.GradedObject.mapTrifunctor").
- The graded left unitor comes from concentrating the unit in degree zero: [`CategoryTheory.GradedObject.mapBifunctorLeftUnitor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GradedObject/Unitor.lean#L104 "CategoryTheory.GradedObject.mapBifunctorLeftUnitor").
