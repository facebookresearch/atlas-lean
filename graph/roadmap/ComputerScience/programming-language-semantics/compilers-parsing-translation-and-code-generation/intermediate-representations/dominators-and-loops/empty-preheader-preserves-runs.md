# An empty preheader preserves runs

Consider a finite control-flow graph with a start node. A state consists of a node and a store assigning a value to every variable. Expressions are total, deterministic, side-effect free and depend only on the variables they read. Use these steps:

- An assignment $x\leftarrow e$ updates $x$ to the value of $e$ in the old store and takes its sole outgoing edge.
- A skip takes its sole outgoing edge without changing the store.
- A branch evaluates a Boolean expression and takes its true or false edge without changing the store.
- A return has no successor and reports the value of its expression.

The observation of a maximal run is its return value or, for an infinite run, divergence.

Let $L$ be a natural loop with header $h$. Redirect every edge from outside $L$ to $h$ through a fresh skip node $p$ with successor $h$. Leave edges from inside $L$ unchanged. If $h$ was the start, start at $p$ instead.

For every initial store, deleting the states at $p$ gives a bijection from maximal runs of the modified graph to maximal runs of the original graph, preserving the observation.

## Depends on

- [Back edges and natural loops](back-edges-and-natural-loops.md): the header and the edges entering the loop.
- [Notions of semantic preservation](../../compiler-correctness/notions-of-semantic-preservation.md): equality of the two behavior sets.

## Proof depends on

- [Bisimulation iff](../../compiler-correctness/bisimulation-iff.md): reduce equality of behavior sets to the two inclusions.

## Expansion

Check the preheader convention against the cited notes. Distinguish an initial entry at the header from a back edge.

## Sources

Andrew Myers, *Control-flow analysis*, Cornell CS 4120 lecture notes, Spring 2022, Loop-invariant code motion, Analysis and Code transformation, for the transformation setting. The result for the specified semantics is derived here.
