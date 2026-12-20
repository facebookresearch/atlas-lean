# The tensor product of graded objects

Let $I$ be an additive monoid and $C$ a monoidal category. For $I$-graded objects $X,Y$, assume that for each $n\in I$ the coproduct over all $(i,j)\in I\times I$ with $i+j=n$ exists. The degree-$n$ component of their tensor is the coproduct of $X_i\otimes Y_j$ over ordered pairs with $i+j=n$.

## Idea

A homogeneous tensor has the sum of the two input degrees. Keeping every way to obtain the same sum accounts for the coproduct rather than a single summand.

## Statements

- [The tensor product of graded objects](statement.md) (`CategoryTheory.GradedObject.Monoidal.tensorObj`)

## In Mathlib

- For the two chosen factorizations of the triple-degree indexing map, lift a bifunctor associator when the intermediate reindexed coproducts exist and both iterated constructions satisfy the triple-coproduct compatibility conditions: [`CategoryTheory.GradedObject.mapBifunctorAssociator`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GradedObject/Associator.lean#L54 "CategoryTheory.GradedObject.mapBifunctorAssociator").
- Apply a curried bifunctor to the separate degrees of two graded objects: [`CategoryTheory.GradedObject.mapBifunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GradedObject/Bifunctor.lean#L38 "CategoryTheory.GradedObject.mapBifunctor").
- For a commutative additive grading with decidable equality, lift a braiding on the coefficient category to graded objects when all graded tensors exist, both triple-tensor compatibility conditions and the fourfold extensionality condition hold, and the coefficient category has an initial object preserved by tensoring on either side: [`CategoryTheory.GradedObject.braidedCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GradedObject/Braiding.lean#L160 "CategoryTheory.GradedObject.braidedCategory").
- The corresponding trifunctor construction organizes triples of degrees: [`CategoryTheory.GradedObject.mapTrifunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GradedObject/Trifunctor.lean#L59 "CategoryTheory.GradedObject.mapTrifunctor").
- For a bifunctor $F:C\times D\to D$, suppose $C$ has an initial object and each $F(-,Y)$ preserves it. Given $X$ with $F(X,-)\cong 1_D$, the graded left unitor exists for reindexing $p$ with $p(0,j)=j$ when the first index has zero and decidable equality and the required reindexed coproducts exist: [`CategoryTheory.GradedObject.mapBifunctorLeftUnitor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GradedObject/Unitor.lean#L104 "CategoryTheory.GradedObject.mapBifunctorLeftUnitor").
