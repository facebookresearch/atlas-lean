# Bivalence after pruning on unequal inputs

In a two-process wait-free binary consensus protocol, fix different input bits and the protocol's initial object states. Prune the full computation tree by the rule for $1$-valent responses.

The root of the pruned tree is bivalent. For each bit $b$, a retained finite schedule reaches a decision of $b$ by $P_0$.

## Depends on

- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Process choices after pruning 1-valent responses](pruning-one-valent-responses.md)
- [Critical nodes in two-process computation trees](critical-nodes-in-two-process-computation-trees.md)

## Proof depends on

- [Schedule replay in a full subtree](schedule-replay-in-a-full-subtree.md)

## Expansion

Check the solo executions of the two processes against the respective unanimous inputs with the same object states. When $P_1$ decides first, justify the retained extension to a decision by $P_0$.

## Sources

Root bivalence is derived here using the private inputs and wait-freedom of the linked consensus model.
