# Reachability in live, bounded and cyclic free-choice nets is decidable in polynomial time

There is a polynomial-time algorithm that, given a [live](../../liveness-and-deadlock-freedom.md), [bounded](../../boundedness-and-safeness.md) and [cyclic](home-markings-and-cyclic-petri-nets.md) net $(N,M_0)$ that is [extended free-choice](../extended-free-choice-nets.md), whose net is connected and has at least one place and one transition, and a marking $M$, decides whether $M$ is reachable from $M_0$.

## Depends on

- [Home markings and cyclic Petri nets](home-markings-and-cyclic-petri-nets.md)
- [Reachability set and reachability graph](../../reachability-set-and-reachability-graph.md)
- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)
- [Agreement of markings on all S-invariants](../../invariants-siphons-and-traps/agreement-on-all-s-invariants.md)
- [Siphons and traps](../../siphons-and-traps.md)
- [The complexity class P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)

## Proof depends on

- [Reachability theorem for live, bounded and cyclic free-choice nets](reachability-theorem-for-live-bounded-cyclic-free-choice-nets.md)
- [The home-marking problem for live and bounded free-choice nets is solvable in polynomial time](polynomial-time-home-marking-for-live-bounded-free-choice-nets.md)

## Proof outline

The algorithm checks whether $M$ and $M_0$ agree on all S-invariants by solving a system of linear equations, and checks whether $M$ marks every trap by computing the largest trap contained in the set of places unmarked by $M$.

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf> (read 12 December 2026), Theorem 9.7 and proof, printed p. 194, using Theorem 2.34 for S-invariant agreement and Theorem 8.12 for the trap test.
