# Delete relaxation

Let a STRIPS task be in [positive normal form](positive-normal-form-of-a-strips-task.md). The *delete relaxation* $o^+$ of an [operator](../propositional-strips-semantics/operator.md) $o$ of the task is the operator with the same precondition and add list and the empty delete list, and the *relaxation* of a sequence of operators $\pi = (o_1, \dots, o_n)$ is $\pi^+ = (o_1^+, \dots, o_n^+)$. The delete relaxation of the task is the task with the same initial state and goal whose operators are the $o^+$. A *relaxed plan from a [state](../propositional-strips-semantics/state.md) $s$* is a sequence of operators of the relaxed task that [executes](../propositional-strips-semantics/executes.md) from $s$, each operator applicable in turn, to a [goal state](../propositional-strips-semantics/is-goal-state.md); a *relaxed plan* of the task is a relaxed plan from its initial state.

## Depends on

- [Positive normal form of a STRIPS task](positive-normal-form-of-a-strips-task.md)
- [STRIPS task](../propositional-strips-semantics/task.md)
- [STRIPS operator](../propositional-strips-semantics/operator.md)
- [STRIPS state](../propositional-strips-semantics/state.md)
- [Strict execution of a STRIPS plan](../propositional-strips-semantics/executes.md)
- [Goal state of a STRIPS task](../propositional-strips-semantics/is-goal-state.md)

## Proof depends on

None.

## Sources

- M. Helmert, *Foundations of Artificial Intelligence*, University of Basel, lecture slides of spring 2026, Chapter F3, "Automated Planning: Delete Relaxation" (April 29, 2026): Definitions (relaxation of actions) and (relaxation of planning tasks), the terminology of relaxed plans, and Definition (optimal relaxation heuristic $h^+$), which relaxes a task with an arbitrary state as its initial state. <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f03-handout4.pdf>
