# Live agreement across a loop visit

Use the [graph steps and observations](empty-preheader-preserves-runs.md) with a natural loop $L$ and header $h$. A visit begins at $h$ on entry from outside or at program start and lasts up to the first edge leaving $L$, or forever if there is none. Edges back to $h$ do not start new visits.

Use the original graph for all tests. A variable is live before a node if some finite graph path from it reads that variable before any intervening assignment to it. Count return expressions as reads and evaluate an assignment's right-hand side before its write. A definition reaches a use if there is a path from its write to that read without another write to the variable.

Choose a list of distinct assignments in $L$ with the following properties:

- Each destination has just one definition in $L$ and is not live before $h$.
- On each edge leaving $L$ where a destination is live before the successor, its definition dominates the source of that edge.
- For every operand of a listed assignment, either no definition in $L$ reaches the use or the only reaching definition in the whole graph is an earlier assignment in the list. Count initial values as definitions at a virtual entry.

Compare an original visit to one that first executes the list in order, then runs the same loop with the listed assignments replaced by skips. Start with stores agreeing on the variables live before $h$, prior to executing the list. Then both visits follow the same nodes of $L$. Either both stay in $L$ forever or both leave by the same edge with stores agreeing on all variables live before its successor.

## Depends on

- [An empty preheader preserves runs](empty-preheader-preserves-runs.md)
- [Back edges and natural loops](back-edges-and-natural-loops.md): the header and the edges entering the loop.
- [Reaching definitions analysis](../../../static-analysis/classical-dataflow-analyses/reaching-definitions-analysis.md): the operand convention and the order of the moves.
- [Live-variables analysis](../../../static-analysis/live-variables-analysis.md)
- [Dominance](../dominance-and-static-single-assignment-form.md)

## Proof depends on

- [Reaching definitions analysis is a may analysis](../../../static-analysis/mem-reaching-definitions-of-reaches.md): account for definitions along execution paths, using the predecessor join before a use.

## Expansion

Check the assignment conditions against the cited notes. Treat an operand with both an outside and an inside reaching definition separately from one with a unique inside definition.

## Sources

Andrew Myers, *Control-flow analysis*, Cornell CS 4120 lecture notes, Spring 2022, Loop-invariant code motion, Analysis and Code transformation, for the transformation setting. The result for the specified semantics is derived here.
