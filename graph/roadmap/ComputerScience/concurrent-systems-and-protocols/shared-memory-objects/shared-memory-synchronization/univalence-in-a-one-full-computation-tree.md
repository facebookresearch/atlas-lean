# Univalence in a 1-full computation tree

Fix a computation tree from one initial configuration of a wait-free binary consensus or equality negation algorithm for two processes $P_0,P_1$. The tree starts at the empty schedule and extends each finite schedule in it by at least one legal step of each process, possibly omitting some responses. For $b \in \{0,1\}$, a node is *$b$-valent* if $P_0$ is not in a decision state for $1-b$ at that node or any of its descendants in the tree. A node is *univalent* if it is $b$-valent for some $b$.

Suppose the tree is *1-full*: at every $1$-valent node it contains every legal finite continuation. Let $s$ and $t$ be univalent nodes of this tree. If every object has the same state at $s$ as at $t$ and at least one of the two processes has the same local state at both nodes, then $s$ and $t$ have the same valence.

## Depends on

- [The asynchronous shared-memory model](../the-asynchronous-shared-memory-model.md)
- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Equality negation](equality-negation.md)
- [Progress conditions for concurrent implementations](../progress-conditions-for-concurrent.md)

## Proof depends on

- [Schedule replay in a full subtree](schedule-replay-in-a-full-subtree.md)

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §§6.1–6.2, pp. 14–16 (trees and valence), §6.3, pp. 16–17 (Lemmas 6.2–6.4 and the definition of 1-fullness).
