# Process choices after pruning 1-valent responses

Fix an initial configuration of a wait-free binary consensus protocol for $P_0,P_1$ with possibly nondeterministic shared objects. Let $T$ be its full tree of finite schedules, with each edge recording the process, object, operation and response. In any such tree, a node is $b$-valent if $P_0$ is in no decision state for $1-b$ at that node or any descendant, for $b\in\{0,1\}$.

Retain the root. At every retained node, discard a child and its entire subtree exactly when the child is $1$-valent in $T$ and some other child of the same process is not $1$-valent in $T$. Retain all other children. Write $T'$ for the resulting tree.

At every node of $T'$, each process has at least one child in $T'$. Thus $T'$ is a computation tree for the same initial configuration.

## Depends on

- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Critical nodes in two-process computation trees](critical-nodes-in-two-process-computation-trees.md)
- [Univalence in a 1-full computation tree](univalence-in-a-one-full-computation-tree.md)

## Proof depends on

None.

## Expansion

Check survival separately for each process, including a process with only one response. Test the valence of each sibling in the full tree before deleting any descendants.

## Sources

The survival statement is derived here from the pruning rule and totality of the object specifications.
