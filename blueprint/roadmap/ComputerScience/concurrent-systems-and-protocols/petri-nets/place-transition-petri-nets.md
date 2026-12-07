# Place/transition Petri nets

A *Petri net* is a 5-tuple $(P, T, F, W, M_0)$ where $P$ and $T$ are finite disjoint sets of places and transitions with $P \cup T \ne \emptyset$, $F \subseteq (P \times T) \cup (T \times P)$ is the set of arcs, $W : F \to \{1, 2, 3, \dots\}$ is the weight function, and $M_0 : P \to \mathbb{N}$ is the initial marking; $N = (P, T, F, W)$ is the net and $(N, M_0)$ the marked net. Equivalently, $F$ and $W$ are given by the weights $w(p, t)$ and $w(t, p)$ of the arcs from a place $p$ to a transition $t$ and from $t$ to $p$, taken to be $0$ when there is no such arc: $F$ is the set of pairs of positive weight.

## Remarks

Markings, presets and postsets, ordinary nets, enabling, firing and firing sequences, which the sources define with the net, are left to pages of their own.

## Sources

- T. Murata, "Petri nets: Properties, analysis and applications", *Proceedings of the IEEE* 77(4):541–580, 1989, Section II and Table 2 (the formal definition).
- J. Esparza and M. Nielsen, "Decidability issues for Petri nets – a survey", BRICS Report Series RS-94-8, Aarhus University, 1994, <https://arxiv.org/abs/2411.01592>, Section 2 (unweighted nets $(S, T, F)$, the case where every arc has weight one, and Petri nets $(N, M_0)$).
