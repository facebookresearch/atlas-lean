# Dead transitions in the coverability tree

Let $(N,M_0)$ be a weighted place/transition Petri net in which every place and every transition is incident with at least one arc. For any transition $t$ of $N$, the following are equivalent:

- $t$ is dead: no marking reachable from $M_0$ enables it.
- The coverability tree of $(N,M_0)$ has no edge labelled $t$.

## Depends on

- [Place/transition Petri nets](../../place-transition-petri-nets.md)
- [The coverability tree](../coverability-tree.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)
- [Reachability set and reachability graph](../../reachability-set-and-reachability-graph.md)

## Proof depends on

- [Coverability tree labels cover all reachable markings](reachable-markings.md)

## Sources

- T. Murata, [*Petri nets: Properties, analysis and applications*](https://docenti.ing.unipi.it/~a009435/issw/extra/murata.pdf), *Proceedings of the IEEE* 77(4), 1989, §II, Table 2 and firing rule (p. 543), §IV-C (p. 548, level 0), §V-A (p. 550, property 3), and §VI-A (p. 553, convention on isolated places and transitions).
