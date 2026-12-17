# Two-counter halting reduces to bounded execution

A deterministic two-counter machine has program states $1,\ldots,\ell$ for an integer $\ell\ge 1$, two counters indexed by $0,1$ with nonnegative integer values, and one instruction at each state. An increment instruction adds one to its named counter and jumps to a specified state. A conditional decrement instruction subtracts one from its named counter and jumps to a specified state if the counter is positive; otherwise it jumps to a specified zero-branch state without changing the counters. A halt instruction ends the execution. All jump destinations are program states, and an instruction leaves any counter it does not name unchanged. Execution starts at state $1$ with both counters zero.

If an algorithm can decide, for every such machine, whether there are nonnegative integers $b_0,b_1$ such that counter $i$ never exceeds $b_i$ along the execution for each $i\in\{0,1\}$, then an algorithm can decide, for every such machine, whether its execution reaches a halt instruction.

## Depends on

- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Uli Schlachter, "Bounded Petri Net Synthesis from Modal Transition Systems is Undecidable", 27th International Conference on Concurrency Theory (CONCUR 2016), LIPIcs 59, Article 15 (2016), doi:10.4230/LIPIcs.CONCUR.2016.15; Section 2, Definition 5 and the paragraph immediately following it, p. 15:4.
