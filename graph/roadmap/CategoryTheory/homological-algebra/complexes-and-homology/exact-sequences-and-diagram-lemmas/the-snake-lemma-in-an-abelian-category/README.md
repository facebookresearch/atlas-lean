# The snake lemma in an abelian category

Consider a commuting diagram of two three-term rows in an abelian category. Assume both rows are exact at the middle, the last arrow of the upper row is epic and the first arrow of the lower row is monic. For the vertical maps $u,v,w$, the induced sequence of their three kernels followed by their three cokernels, with the connecting map from $\ker w$ to $\operatorname{coker}u$, is exact at all four interior terms.

## Idea

To move from the last kernel to the first cokernel one lifts across the upper row and descends in the lower row. The cokernel removes the ambiguity in that lift.

## Statements

- [The snake lemma in an abelian category — statement](statement.md) (`CategoryTheory.ShortComplex.SnakeInput.snake_lemma`)

## In Mathlib

- [Construct the connecting linear map from explicit lifts for module rows (`SnakeLemma.δ`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/SnakeLemma.lean#L109 "SnakeLemma.δ")
