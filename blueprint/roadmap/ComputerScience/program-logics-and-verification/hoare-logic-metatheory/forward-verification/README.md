# Forward verification by strongest postconditions

For partial correctness, checking that the strongest postcondition entails the target is equivalent to checking that the initial assertion entails the weakest liberal precondition. Both tests quantify over exactly the same terminating executions.

## Idea

Backward reasoning asks which inputs can safely lead to the target; here “safely” means only that every normal final state satisfies the target. Forward reasoning asks which final stores are possible. For `x := x + 1` started with `x = 4`, the answer is `x = 5`, not the result of substituting `x + 1` for `x` in the precondition. The old value needs a name of its own. Keeping the precondition and adding the equation fails too: for `x := 3` from `x = 4` it gives the contradiction `x = 4 ∧ x = 3`.

## Statements

- [Forward and backward characterizations of a partial-correctness triple](forward-and-backward.md)
- [Final-state strongest postcondition](final-image.md)
- [Forward assignment with an old-value witness](forward-assignment.md)
- [Forward rules for sequencing, choice and tests](forward-composition.md)
