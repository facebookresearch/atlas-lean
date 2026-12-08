# Reachability in live and bounded free-choice nets is NP-hard

The problem that asks, given a [live](../part-01/liveness-and-deadlock-freedom.md) and [bounded](../part-01/boundedness-and-safeness.md) net $(N, M_0)$ that is [extended free-choice](extended-free-choice-nets.md) and a marking $M$, whether $M$ is reachable from $M_0$, is NP-hard.

## Depends on

- [Extended free-choice nets](extended-free-choice-nets.md)
- [Liveness and deadlock-freedom of Petri nets](../part-01/liveness-and-deadlock-freedom.md)
- [Boundedness and safeness of Petri nets](../part-01/boundedness-and-safeness.md)
- [Reachability set and reachability graph](../part-01/reachability-set-and-reachability-graph.md)
- [NP-complete decision problems](../../../../../TheoryOfComputation/structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Cook–Levin theorem: SAT is NP-complete](../../../../../TheoryOfComputation/structural-complexity/cook-levin-and-np-theory/cook-levin-for-dense-cnf-sat-on-the-canonical-cl/cook-levin-sat-np-complete.md)

## Sources

- J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of 18 June 2019, <https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf>, Theorem 5.3.16 with its proof, a reduction from satisfiability through the modules of Figures 5.7–5.9, pp. 115–117.
