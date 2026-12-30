# Opposite process valences at a critical node

Consider the pruned computation tree of a two-process wait-free binary consensus protocol. At every critical node the processes can be named $p,q$ so that all retained $p$-children are $0$-valent and every legal $q$-child survives and is $1$-valent in the pruned tree. The names need not agree with the input bits or the indices of the processes.

## Depends on

- [Process choices after pruning 1-valent responses](pruning-one-valent-responses.md)
- [Critical nodes in two-process computation trees](critical-nodes-in-two-process-computation-trees.md)
- [Univalence in a 1-full computation tree](univalence-in-a-one-full-computation-tree.md)

## Proof depends on

- [Valence of responses to one pending operation](valence-of-sibling-responses.md)

## Expansion

Check that each child has a decision by $P_0$ at or below it, and that decisions witnessing both bits at the critical node pass through children. Separate the process making the step from the response it receives.

## Sources

The orientation of the two processes is derived here from the sibling criterion and criticality.
