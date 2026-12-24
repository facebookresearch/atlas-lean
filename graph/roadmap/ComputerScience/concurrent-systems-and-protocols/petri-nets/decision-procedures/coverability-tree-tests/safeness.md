# Safeness from the coverability tree

Let $(N,M_0)$ be a weighted place/transition Petri net in which every place and every transition is incident with at least one arc. The net is safe if and only if every label $L$ of a node in its coverability tree satisfies $L(p) \in \{0,1\}$ for every place $p$.

## Depends on

- [Place/transition Petri nets](../../place-transition-petri-nets.md)
- [The coverability tree](../coverability-tree.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)

## Proof depends on

- [Boundedness from the coverability tree](boundedness.md)
- [Coverability tree labels cover all reachable markings](reachable-markings.md)

## Sources

- T. Murata, [*Petri nets: Properties, analysis and applications*](https://docenti.ing.unipi.it/~a009435/issw/extra/murata.pdf), *Proceedings of the IEEE* 77(4), 1989, §II, Table 2 (p. 543), §V-A (p. 550, property 2), and §VI-A (p. 553, convention on isolated places and transitions).
