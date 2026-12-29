# Critical nodes in two-process computation trees

Fix an initial configuration of a wait-free binary consensus or equality negation algorithm for two processes $P_0,P_1$. A computation tree is rooted at the empty schedule. Its nodes are finite schedules possible from that configuration, with each step recording the process, operation, object and response. Each edge appends a single step. At every node, **each** process has at least one step represented among the children, but the tree need not include every possible response.

A node is *bivalent* if among its descendants in this tree there is one where $P_0$ has decided $0$ and one where $P_0$ has decided $1$. It is *univalent* if one of these decisions is excluded. A *critical* node is bivalent with only univalent children.

If the root is bivalent, the tree contains a critical node.

## Depends on

- [The asynchronous shared-memory model](../the-asynchronous-shared-memory-model.md)
- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Equality negation](equality-negation.md)
- [Progress conditions for concurrent implementations](../progress-conditions-for-concurrent.md)

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §§6.1–6.2, pp. 14–16 (trees and valence), and §6.3, pp. 16–18, Lemma 6.7.
