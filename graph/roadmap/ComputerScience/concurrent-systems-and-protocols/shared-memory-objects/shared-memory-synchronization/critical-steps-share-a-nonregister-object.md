# Critical steps share an object other than a register

At any critical node of a pruned two-process wait-free binary consensus tree, the pending operations of the two processes access the same shared object. That object cannot be an atomic read/write register, whose reads leave its value unchanged and whose writes replace it and return a fixed acknowledgment.

## Depends on

- [Process choices after pruning 1-valent responses](pruning-one-valent-responses.md)
- [Critical nodes in two-process computation trees](critical-nodes-in-two-process-computation-trees.md)
- [The asynchronous shared-memory model](../the-asynchronous-shared-memory-model.md)

## Proof depends on

- [Opposite process valences at a critical node](opposite-process-valences-after-pruning.md)
- [Excluded step orders at a pruned critical node](excluded-orders-of-opposite-steps.md)

## Expansion

Check commutation on distinct objects with the actual retained responses. For a common register check two reads, both orders of a read and a write, and two writes, including writes of equal values. Exclude a dummy step at a critical node.

## Sources

The common-object restriction and register exclusion are derived here for the pruned tree.
