# Behavior preservation for dependency-ordered hoisting

Let $L$ be a natural loop with header $h$ in a control-flow graph whose instructions are assignments and conditional branches over expressions that are *total*: evaluating them has no side effects, cannot fail and always terminates. Give $L$ a *preheader*: a new node $p$ that receives every edge entering $h$ from outside $L$ and has the single edge $p \to h$.

For this preservation problem use the following convention for operands. An expression in $L$ is loop-invariant if, at each variable use, either all reaching definitions lie outside $L$ or there is exactly one reaching definition in total, it lies in $L$ and its right-hand side is loop-invariant. Use the greatest fixed point of this test, starting with all expressions in $L$.

Consider assignments $x\leftarrow e$ with such a right-hand side that satisfy the three conditions of the assignment test: uniqueness of the definition in $L$, dominance at the exits where $x$ is live on leaving, and no live-in value of $x$ at $h$.

**Preservation goal.** Move a sequence of these assignments, one at a time, from $L$ to the end of $p$. Require dependency order: each definition in $L$ reaching an operand of a moved assignment must already have been moved. Show that the original and transformed programs have the same observable behaviors.

Myers's notes give the expression screening and assignment conditions, not a proof of this preservation goal for a sequence of moves.

## Depends on

- [Back edges and natural loops](back-edges-and-natural-loops.md): the header and the edges entering the loop.
- [Reaching definitions analysis](../../../static-analysis/classical-dataflow-analyses/reaching-definitions-analysis.md): the operand convention and the order of the moves.
- [Greatest fixed point of a monotone map](../../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md): the recursive test on expressions.
- [Assignment test for loop-invariant code motion](assignment-test-for-loop-invariant-code-motion.md): the checks on the destination variable.
- [Notions of semantic preservation](../../compiler-correctness/profile-2.md): equality of the two behavior sets.

## Proof depends on

- [Finite iteration computes the greatest fixed point](../../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/mem-gfp-fin-iff-gfp.md): relate deletion on a finite set of expression occurrences to the greatest fixed point.
- [Reaching definitions analysis is a may analysis](../../../static-analysis/mem-reaching-definitions-of-reaches.md): account for definitions along execution paths, using the predecessor join before a use.
- [Bisimulation iff](../../compiler-correctness/bisimulation-iff.md): reduce equality of behavior sets to the two inclusions.

## Expansion

- Give small-step rules for the graph language, including the observations on termination and divergence. Specify preheader insertion and the replacement of a moved instruction at its old position. Prove that inserting the empty preheader preserves behavior.
- Relate the operand convention to the elimination test. Account for uses reached by both an external and an internal definition, and check the order in which a moved assignment obtains its operands.
- Establish equality of observable behaviors for the dependency-ordered sequence under the stated totality hypothesis, including paths that skip an assignment, exits with live values and repeated visits to the header.

## Sources

- [Andrew Myers, *Control-flow analysis*, Cornell CS 4120 lecture notes, Spring 2022][myers2022controlflow], “Loop-invariant code motion”, “Analysis” and “Code transformation”.

[myers2022controlflow]: https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/cflow/index.html
