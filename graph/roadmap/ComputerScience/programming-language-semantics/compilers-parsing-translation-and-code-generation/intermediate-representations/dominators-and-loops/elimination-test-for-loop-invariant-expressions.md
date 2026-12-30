# Elimination test for loop-invariant expressions

Let $L$ be a loop in a control-flow graph. Myers's analysis first computes reaching definitions. Its initial candidate set $I$ contains every expression in $L$, including subexpressions.

In each round discard a candidate $e$ if any of the following tests applies:

- A memory location read by $e$ may change during the loop.
- Evaluating $e$ may have an effect that rules out moving it, such as raising an exception or failing to terminate.
- Some variable $x$ used by $e$ has more than one definition in $L$, or it has just one definition $x\leftarrow f$ in $L$ and $f\notin I$.

Repeat the deletions until a round leaves $I$ unchanged. The remaining candidates are the expressions classified as loop-invariant by this analysis.

## Depends on

- [Back edges and natural loops](back-edges-and-natural-loops.md): the loop and its header.
- [Reaching definitions analysis](../../../static-analysis/classical-dataflow-analyses/reaching-definitions-analysis.md): the definitions supplying operands at a use.

## Proof depends on

None.

## Sources

- [Andrew Myers, *Control-flow analysis*, Cornell CS 4120 lecture notes, Spring 2022][myers2022controlflow], “Loop-invariant code motion”, “Analysis”, steps 1–3, including the deletion tests in step 3.

[myers2022controlflow]: https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/cflow/index.html
