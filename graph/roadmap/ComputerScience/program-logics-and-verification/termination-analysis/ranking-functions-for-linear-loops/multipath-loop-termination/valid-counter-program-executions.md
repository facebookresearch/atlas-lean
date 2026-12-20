# Valid executions of counter programs with separate tests

A deterministic counter program has $r$ counters and a list of $m$ instructions. The labels $1,\ldots,m$ index the list, and $m+1$ is the halt label. A valid configuration consists of one of these $m+1$ labels and a vector $a\in\mathbb N^r$ of counter values, with zero allowed.

At each label $j\le m$ the instruction names a counter $i\in\{1,\ldots,r\}$ and has one of three forms:

- Increment: add one to $a_i$ and go to $j+1$.
- Decrement: subtract one from $a_i$ and go to $j+1$.
- Test: go to its first target if $a_i>0$ and to its second target if $a_i=0$. Both targets lie in $\{1,\ldots,m+1\}$ and may coincide.

Only the named counter changes in the first two cases. A test changes no counter. There is no instruction at the halt label. A valid execution is a finite or infinite sequence of valid configurations following these instructions. In particular, decrementing zero gives $-1$, not a valid next counter value. This definition considers only steps between valid configurations and does not prescribe any continuation through invalid ones.

The convention here allows an empty list, with the halt label alone. With no counters only that list is possible.

This model differs from [One step of a counter machine](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-step.md), whose labels start at $0$, whose decrement leaves a zero register at $0$, and whose test jumps on zero and otherwise falls through to the next label.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. M. Ben-Amram, S. Genaim, J. Ouaknine and J. Worrell, *Termination Analysis of Linear-Constraint Programs*, [survey, arXiv:2509.06752v3](https://arxiv.org/pdf/2509.06752v3), §2.1.1, p. 5 (natural numbers), §2.3, pp. 12–13 (executions) and §2.3.3, p. 17 (instructions, valid configurations and successors). The restriction to valid configurations makes explicit how the page treats subtraction at zero.
