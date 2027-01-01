# Excluded step orders at a pruned critical node

At a critical node of a pruned two-process wait-free binary consensus tree, let all retained children of $p$ be $0$-valent and all retained children of the other process $q$ be $1$-valent. Letters in a schedule suffix name the processes taking the successive steps. Each occurrence of a step includes a specified legal response.

From this node fix any retained path $pq$, with first step $p$. Every legal suffix $q$ or $qp$ from the same node in the full tree is retained. Compare either endpoint on the fixed path, after $p$ or after $pq$, with any such endpoint after $q$ or $qp$. If all objects agree, the local states of both processes must differ between the endpoints.

In particular, $pq$ and $qp$ cannot give the same configuration. The endpoints of $pq$ and $q$ cannot agree on all objects and the local state of $q$. The endpoints of $qp$ and the retained $p$ cannot agree on all objects and the local state of $p$.

## Depends on

- [Process choices after pruning 1-valent responses](pruning-one-valent-responses.md)
- [Critical nodes in two-process computation trees](critical-nodes-in-two-process-computation-trees.md)

## Proof depends on

- [Univalence in a 1-full computation tree](univalence-in-a-one-full-computation-tree.md)
- [Valence of responses to one pending operation](valence-of-sibling-responses.md)
- [Full subtrees after pruning 1-valent responses](one-fullness-after-pruning.md)
- [Schedule replay in a full subtree](schedule-replay-in-a-full-subtree.md)

## Expansion

Check membership of the chosen $pq$ in the pruned tree before comparing it with a full-tree schedule. For endpoints agreeing on one process, check that a solo continuation taking that process to a decision from the $0$-valent endpoint replays from the $1$-valent endpoint. Account for an empty continuation and for the case where the common process is $P_1$.

## Sources

The exclusion is derived here using schedule replay and univalence in a 1-full tree.
