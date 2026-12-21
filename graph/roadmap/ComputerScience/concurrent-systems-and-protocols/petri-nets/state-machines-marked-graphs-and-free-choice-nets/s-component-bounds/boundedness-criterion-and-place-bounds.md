# Hack's boundedness criterion and exact place bounds

Let $(N,M_0)$ be a live ordinary extended free-choice net. Assume that $N$ is connected and has at least one place and one transition. The boundedness criterion to establish is that $(N,M_0)$ is bounded if and only if every place belongs to an S-component of $N$.

For a bounded net under these hypotheses, the target for each place $p$ is

$$
\max_{M \in R(M_0)} M(p) = \min_{X : p \in P_X} \sum_{q \in P_X} M_0(q),
$$

where $R(M_0)$ is the set of reachable markings and $X$ ranges over S-components with place set $P_X$ containing $p$.

## Depends on

- [Place/transition Petri nets](../../place-transition-petri-nets.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)
- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)
- [S-components of a net](../s-components.md)
- [Reachability set and reachability graph](../../reachability-set-and-reachability-graph.md)

## Proof depends on

- [Siphons and traps](../../siphons-and-traps.md)
- [An S-component cover bounds every marking of a strongly connected extended free-choice net](boundedness-from-an-s-component-cover.md) (sufficiency in the strongly connected case only)

## Expansion

- For necessity, show that every place of a live bounded net under these hypotheses lies in an inclusion-minimal nonempty siphon.
- Show that each such minimal siphon is the place set of an S-component.
- For sufficiency, use conservation of the token count on each S-component to obtain the bound for its places without assuming strong connectivity of $N$.
- For each place, show that some reachable marking attains the minimum in the formula.

## Sources

- J. Esparza, *Petri Nets*, Technical University of Munich, lecture notes of 18 June 2019, <https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf>, Theorem 5.3.13 (boundedness criterion) and Proposition 5.3.14 (exact place bounds), p. 114 (not read; unverified).
- Matěj Ošťádal, [*New look at some parts of free-choice Petri net theory*](https://www.itspy.cz/wp-content/uploads/2025/09/it_spy_2025_diplomova_prace_36.pdf), master's thesis, Palacký University Olomouc, 2025, §2.4, p. 4 (minimal siphons), convention after Lemma 6 and Definition 7, p. 7, and §4.2, Lemma 16 and Corollary 2, pp. 16–18 (sufficiency under strong connectivity only).
