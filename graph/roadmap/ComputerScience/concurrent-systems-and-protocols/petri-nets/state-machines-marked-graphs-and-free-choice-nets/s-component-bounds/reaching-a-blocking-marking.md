# Reaching a marking that enables just one cluster

Let $N$ be a finite ordinary, strongly connected extended free-choice net with at least one place and a nonempty set $T$ of transitions. Suppose that $(N,M_0)$ is live and bounded. For every cluster $C$ of $N$ there is a finite firing sequence from $M_0$, using only transitions in $T\setminus C$, that reaches a marking $M_C$ with

$$
\{t\in T : t\text{ is enabled at }M_C\}=T\cap C.
$$

Such a marking is called a *blocking marking* for $C$.

## Depends on

- [Place/transition Petri nets](../../place-transition-petri-nets.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)
- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Clusters of a net](../clusters-of-a-net.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)
- [Reachability set and reachability graph](../../reachability-set-and-reachability-graph.md)

## Proof depends on

- [Directing an allocation toward a prescribed node](directed-allocation.md)

## Sources

- Matěj Ošťádal, [*New look at some parts of free-choice Petri net theory*](https://www.itspy.cz/wp-content/uploads/2025/09/it_spy_2025_diplomova_prace_36.pdf), master's thesis, Palacký University Olomouc, 2025, convention after Lemma 6 and Definition 7, p. 7, §3.1, p. 8 (clusters), and Appendix C, Definitions 27 and 29, Propositions 7–8 and Theorem 30, pp. 38–40 (existence from the initial marking without firing the cluster, not uniqueness).
