# Proto-S-components

Let $N$ be a finite ordinary, strongly connected extended free-choice net with nonempty place set $P$ and nonempty transition set $T$. For $A\subseteq P$ and $U\subseteq T$, let $X$ consist of the nodes $A\cup U$ and all arcs of $N$ between these nodes.

The subnet $X$ is a *proto-S-component* if $A\cup U$ is nonempty, $X$ is strongly connected and each transition of $U$ has exactly one input place in $A$. A single place with no transitions is allowed.

## Depends on

- [Place/transition Petri nets](../../place-transition-petri-nets.md)
- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)

## Proof depends on

None.

## Sources

- Matěj Ošťádal, [*New look at some parts of free-choice Petri net theory*](https://www.itspy.cz/wp-content/uploads/2025/09/it_spy_2025_diplomova_prace_36.pdf), master's thesis, Palacký University Olomouc, 2025, §2.1, p. 2 (induced subnets), convention after Lemma 6 and Definition 7, p. 7 (the thesis calls extended free-choice nets free-choice), and §4.1, Definition 12 and the paragraph following it, p. 12.
