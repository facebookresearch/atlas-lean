# The tensor product of graded objects

Let $I$ be an additive monoid and $C$ a monoidal category. For $I$-graded objects $X,Y$, assume that for each $n\in I$ the coproduct over all $(i,j)\in I\times I$ with $i+j=n$ exists. The degree-$n$ component of their tensor is the coproduct of $X_i\otimes Y_j$ over ordered pairs with $i+j=n$.

Source: Mathlib, [`CategoryTheory.GradedObject.Monoidal.tensorObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GradedObject/Monoidal.lean#L55 "CategoryTheory.GradedObject.Monoidal.tensorObj").
