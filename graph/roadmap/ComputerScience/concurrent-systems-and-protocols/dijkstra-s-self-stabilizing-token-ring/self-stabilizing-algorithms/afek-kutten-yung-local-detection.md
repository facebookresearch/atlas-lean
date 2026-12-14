# Afek–Kutten–Yung local detection and self-stabilizing spanning trees in dynamic networks

Local detection designs self-stabilizing algorithms around a local condition that holds at every node exactly when the global state is legal. It yields deterministic and randomized algorithms that, once topology changes stop and the network is connected, converge to a rooted spanning tree using a constant number of memory words per edge.

**Theorem (Afek, Kutten and Yung, 1997).** Consider an asynchronous network of $n$ processors that communicate through shared registers with read/write atomicity, under a fair scheduler (every processor takes infinitely many steps). The topology may change by edge failures and recoveries; the analysis concerns executions in which only finitely many changes occur and the graph after the last change is connected. The system may start, and resume after the last change, in an arbitrary state: every register and local variable may hold arbitrary values, while the program code is not corrupted and, in the deterministic version, the unique identities are fixed and correct. A *local detection* condition for a task is a predicate on the state of a processor and of its immediate neighbourhood such that the system is in a globally legal state if and only if the condition holds at every node. Using local detection:

1. for networks whose processors have unique identities, there is a deterministic algorithm such that, in every fair execution, after the last topology change the system reaches a state encoding a rooted spanning tree of the final graph (each node holding a parent pointer and the root's identity), and stays in such states as long as no further change occurs;
2. for anonymous networks whose processors know an upper bound $N \ge n$, there is a randomized algorithm in which processors draw random identities from a range of size polynomial in $N$, such that after the last topology change, with probability $1$, the system reaches and keeps such a state.

Both algorithms use a constant number of memory words per edge at each node, where a memory word has $O(\log N)$ bits, enough for one identity. No guarantee is claimed while topology changes continue: a spanning tree of the whole graph does not exist after a disconnection, and unlimited churn can prevent convergence to a fixed tree.

## Expansion

The paradigm reduces global correctness to checks that each node performs on its own state and its neighbours' states: a violation of the local condition at some node signals an illegal global state, and the algorithm then corrects it. The paper first constructs, for the read/write atomicity model, basic information-transfer primitives that let a node reliably read its neighbours' state despite arbitrary initial register contents, and then defines local detection conditions for a rooted spanning tree, rooted at the node of maximum identity, and proves convergence after the last change. In the randomized version, a node that detects a collision of identities in its neighbourhood, or an inconsistency that cannot be explained by distinct identities, draws a fresh identity; since the range is polynomial in $N$, with probability $1$ the identities eventually become distinct, after which the deterministic argument applies.

Key unstated prerequisites needed before this node is ready for formalization:

- The asynchronous read/write-atomicity model with a fair scheduler and arbitrary initial and post-change states.
- Finite topology change sequences with a connected final graph, and the notion of stabilization after the last change.
- Local detection predicates and their equivalence with global legality for rooted spanning trees.
- Random identities from a range polynomial in a known bound $N$, and convergence with probability $1$.

## Depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Self-stabilization](../../local-distributed-algorithms/self-stabilization.md)

## Proof depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Self-stabilization](../../local-distributed-algorithms/self-stabilization.md)

## Sources

- Yehuda Afek, Shay Kutten and Moti Yung, "The local detection paradigm and its applications to self-stabilization", *Theoretical Computer Science* 186(1–2), 1997, pp. 199–229, [https://doi.org/10.1016/s0304-3975(96)00286-1](https://doi.org/10.1016/s0304-3975%2896%2900286-1) (main results, stated in the abstract).
