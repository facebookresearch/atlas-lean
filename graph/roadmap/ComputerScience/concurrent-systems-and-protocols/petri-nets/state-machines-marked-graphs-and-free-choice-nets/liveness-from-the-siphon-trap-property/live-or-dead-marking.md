# Reaching a marking where each transition is live or dead

Let $N$ be an ordinary [Petri net](../../place-transition-petri-nets.md) with places $P$ and transitions $T$, and let $M_0 : P \to \mathbb{N}$ be its initial marking. Write $R(M)$ for the set of markings reachable from a marking $M$ by a finite firing sequence, including the empty sequence.

A transition is *dead* at $M$ if no marking in $R(M)$ enables it. It is *live* at $M$ if for each $M' \in R(M)$ some marking in $R(M')$ enables it.

There is a marking $M \in R(M_0)$ at which every transition is live or dead. If $(N,M_0)$ is not live, one can choose such an $M$ with at least one dead transition.

## Depends on

- [Place/transition Petri nets](../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../reachability-set-and-reachability-graph.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)

## Proof depends on

- [Run? append](../../run-append.md)

## Sources

- Matěj Ošťádal, [*New look at some parts of free-choice Petri net theory*](https://www.itspy.cz/wp-content/uploads/2025/09/it_spy_2025_diplomova_prace_36.pdf), master's thesis, Palacký University Olomouc, 2025, §2.1, p. 2 (finite ordinary nets), §2.3, pp. 3–4 (markings and executions), and §2.5, pp. 5–6 (transition liveness and death, Lemma 3 and its proof). The bibliographic page (p. ii) gives 2025 as the year of defence; the copy read is the one published for the IT SPY 2025 competition, whose [rules](https://www.itspy.cz/wp-content/uploads/2025/09/itspy_2025_pravidla_en.pdf), pp. 1–2, admit only master's theses successfully defended in the 2024/2025 academic year (rules read 19 December 2026).
