# Parallel programs over standard arithmetic

In Apt's general parallel language (GPL), assertions are formulas of a first-order extension $L$ of the language of Peano arithmetic. Use the standard natural numbers, with each added symbol definable in arithmetic using only bounded quantifiers. Program expressions use only nonlogical symbols of $L$. A state is an assignment of natural numbers to a finite set of variables. Write $\sigma\models P$ when the formula obtained by assigning values from $\sigma$ to the free variables of $P$ in its domain is true in this interpretation.

Start with assignments, sequencing, conditionals and while loops. Allow parallel blocks $S_1\parallel\cdots\parallel S_n$ of a positive finite number of components sharing a state. A component is a while program that may also use $\mathbf{await}\ b\ \mathbf{then}\ T$, with $b$ a Boolean guard and $T$ an ordinary while program. Parallel blocks cannot nest, and neither can awaits. A block may occur in a sequence, conditional or loop outside other blocks.

At each step of a block, one component advances. An assignment updates its variable, a conditional selects a branch, and a loop test either exits or leaves the body followed by the loop. A sequence steps in its first unfinished part. An await has a step only if the guard holds and the body terminates: that single step performs the whole body. An ordinary while program has no result if the initial state omits any of its variables. A block finishes when all its components have finished.

The **partial-correctness relation** $\models\{P\}\,S\,\{Q\}$ requires that for every state $\sigma$ satisfying $P$, every final state of a terminating computation of $S$ from $\sigma$ satisfy $Q$. It requires neither termination nor freedom from deadlock.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), *Acta Informatica* 15 (1981), 219–232, §2, pp. 220–221 (GPL, assertions, interpretation, finite states and the sequential constructs), §3, pp. 222–223 (steps, parallel executions and validity), and §5, p. 229 (structural cases beyond a single parallel block).
