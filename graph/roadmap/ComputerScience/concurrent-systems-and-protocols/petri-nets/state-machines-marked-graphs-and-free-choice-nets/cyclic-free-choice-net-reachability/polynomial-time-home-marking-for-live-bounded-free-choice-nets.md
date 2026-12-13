# The home-marking problem for live and bounded free-choice nets is solvable in polynomial time

There is a polynomial-time algorithm that, given a [live](../../liveness-and-deadlock-freedom.md) and [bounded](../../boundedness-and-safeness.md) net $(N,M_0)$ that is [extended free-choice](../extended-free-choice-nets.md), whose net is connected and has at least one place and one transition, and a marking $H$ reachable from $M_0$, decides whether $H$ is a [home marking](home-markings-and-cyclic-petri-nets.md).

## Depends on

- [Home markings and cyclic Petri nets](home-markings-and-cyclic-petri-nets.md)
- [Reachability set and reachability graph](../../reachability-set-and-reachability-graph.md)
- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)
- [Siphons and traps](../../siphons-and-traps.md)
- [The complexity class P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)

## Proof depends on

- [Home Marking Theorem for live and bounded free-choice nets](home-marking-theorem-for-live-bounded-free-choice-nets.md)

## Proof outline

The algorithm computes the largest trap contained in the set of places unmarked by $H$. By the Home Marking Theorem, $H$ is a home marking exactly when this largest trap is empty.

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf> (read 12 December 2026), Theorem 8.12 (Polynomiality of the home marking problem) and proof, printed p. 183.
