# The siphon–trap property implies liveness for extended free-choice nets

Let $N$ be a finite, connected, ordinary Petri net with at least one place and at least one transition. Suppose $N$ is extended free-choice: transitions sharing an input place have identical sets of input places. Let $M_0$ be an initial marking. The implication to establish is that if each nonempty siphon contains a trap with at least one token at $M_0$, then $(N,M_0)$ is live.

## Depends on

- [Place/transition Petri nets](../../place-transition-petri-nets.md)
- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Siphons and traps](../../siphons-and-traps.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)

## Proof depends on

- [Reaching a marking where each transition is live or dead](live-or-dead-marking.md)
- [Marked traps stay marked](../../invariants-siphons-and-traps/marked-traps-stay-marked.md)

## Expansion

- At a marking $M$ where each transition is live or dead and at least one is dead, show that each dead transition has an unmarked input place whose incoming transitions are all dead at $M$.
- Show that choosing one such input place per dead transition gives a nonempty siphon unmarked at $M$, without assuming that all the unmarked places together form a siphon.

## Sources

- J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, 18 June 2019, <https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf>, Theorem 5.3.3 and its proof, pp. 105–107 (not read; unverified).
- Matěj Ošťádal, [*New look at some parts of free-choice Petri net theory*](https://www.itspy.cz/wp-content/uploads/2025/09/it_spy_2025_diplomova_prace_36.pdf), master's thesis, Palacký University Olomouc, 2025, §2.5, Lemma 3, p. 6 (the reachable marking), and §3, Definition 7, p. 7 (the shared-input condition).
