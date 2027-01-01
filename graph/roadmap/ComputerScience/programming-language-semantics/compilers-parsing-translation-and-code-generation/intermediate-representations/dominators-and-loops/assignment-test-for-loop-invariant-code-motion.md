# Assignment test for loop-invariant code motion

Let $L$ be a loop with header $h$ in a control-flow graph. Consider an assignment $d$ of the form $x\leftarrow e$ in $L$, where $e$ has been classified as loop-invariant. Myers's test for moving the assignment itself before $h$ uses the following three conditions together:

1. No other assignment in $L$ defines $x$.
2. At every exit of $L$ where $x$ is live on leaving, $d$ dominates the exit.
3. At uses of $x$ within $L$, the only reaching definition of $x$ is $d$. The header check is that $x$ is not live on entry to $h$.

The expression must not be liable to raise an exception or signal another error when moved.

## Depends on

- [Elimination test for loop-invariant expressions](elimination-test-for-loop-invariant-expressions.md): the test on the right-hand side.
- [Back edges and natural loops](back-edges-and-natural-loops.md): the loop and its header.
- [Dominance and static single assignment form](../dominance-and-static-single-assignment-form.md): dominance of an exit, without assuming static single assignment form.
- [Reaching definitions analysis](../../../static-analysis/classical-dataflow-analyses/reaching-definitions-analysis.md): definitions reaching a use inside the loop.
- [Live-variables analysis](../../../static-analysis/live-variables-analysis.md): liveness at the header and exits.

## Proof depends on

None.

## Sources

- [Andrew Myers, *Control-flow analysis*, Cornell CS 4120 lecture notes, Spring 2022][myers2022controlflow], “Loop-invariant code motion”, “Code transformation”, the first transformation, conditions 1–3, and the final paragraph on errors.

[myers2022controlflow]: https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/cflow/index.html
