# Schedule replay in a full subtree

Consider two computation trees $T$ and $T'$ of the same asynchronous shared-memory algorithm, starting from possibly different initial configurations. Processes are deterministic and objects may have nondeterministic responses. A node is a finite schedule of steps, each specifying the process, object, operation and response. The root is the empty schedule. Edges append one legal step, with at least one child per process at every node.

Let $s$ and $s\sigma$ be nodes of $T$, where juxtaposition denotes concatenation with a finite schedule $\sigma$, possibly empty. Let $t$ be a node of $T'$ with a *full* subtree: it contains every legal finite continuation of $t$. Suppose the configurations at $s$ and $t$ agree on all objects and on the local states of all processes taking steps in $\sigma$.

Then $t\sigma$ belongs to $T'$, and the configurations at $s\sigma$ and $t\sigma$ still agree on all objects and all those processes.

## Depends on

- [The asynchronous shared-memory model](../the-asynchronous-shared-memory-model.md)
- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §§2.1–2.2, pp. 5–6 (steps and schedules), §6.1, pp. 14–15 (computation trees and Lemma 6.1).
