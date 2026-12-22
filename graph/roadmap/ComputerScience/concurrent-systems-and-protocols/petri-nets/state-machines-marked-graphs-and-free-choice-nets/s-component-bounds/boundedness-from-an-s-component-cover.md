# An S-component cover bounds every marking of a strongly connected extended free-choice net

Let $N$ be a finite ordinary, strongly connected extended free-choice net with at least one place and at least one transition. Suppose every place belongs to an S-component. Then $(N,M_0)$ is bounded for every initial marking $M_0$, without a liveness assumption.

More precisely, let $P_X$ be the set of places of an S-component $X$. For every marking $M$ reachable from $M_0$ and every place $p$,

$$
M(p) \le \max_{X \text{ an S-component of } N} \sum_{q \in P_X} M_0(q).
$$

## Depends on

- [Place/transition Petri nets](../../place-transition-petri-nets.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)
- [Extended free-choice nets](../extended-free-choice-nets.md)
- [S-components of a net](../s-components.md) (also the conservation of the token count used in the direct proof)
- [Reachability set and reachability graph](../../reachability-set-and-reachability-graph.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)

## Proof depends on

- [Counting S-components through each place gives a positive S-invariant](cover-multiplicities.md) (alternative proof of boundedness, not of the displayed estimate)
- [A positive S-invariant implies boundedness](../../invariants-siphons-and-traps/positive-s-invariant-implies-boundedness.md) (the weighted bound in that alternative proof)

## Sources

- Matěj Ošťádal, [*New look at some parts of free-choice Petri net theory*](https://www.itspy.cz/wp-content/uploads/2025/09/it_spy_2025_diplomova_prace_36.pdf), master's thesis, Palacký University Olomouc, 2025, §§2.1, 2.3 and 2.5, pp. 2–6 (nets, markings, reachability and boundedness), convention after Lemma 6 and Definition 7, p. 7 (strong connectivity and extended free choice), Definition 10, pp. 11–12 (S-components), and §4.2, Lemma 16 and Corollary 2, pp. 16–18 (the maximum in the first proof and the S-invariant in the second).
