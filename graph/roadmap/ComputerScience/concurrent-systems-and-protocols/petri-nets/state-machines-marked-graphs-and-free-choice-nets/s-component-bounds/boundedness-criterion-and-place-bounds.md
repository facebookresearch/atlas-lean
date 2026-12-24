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
- [S-components of a net](../s-components.md) (also token conservation for sufficiency and the upper bound, without strong connectivity of $N$)
- [Reachability set and reachability graph](../../reachability-set-and-reachability-graph.md)

## Proof depends on

- [S-components cover the places of a live bounded extended free-choice net](s-coverability-of-live-bounded-nets.md) (necessity)
- [An S-component cover bounds every marking of a strongly connected extended free-choice net](boundedness-from-an-s-component-cover.md) (sufficiency in the strongly connected case only)
- [A connected live bounded net is strongly connected](strong-connectivity-of-live-bounded-nets.md)
- [Clusters of a net](../clusters-of-a-net.md)
- [Reaching a marking that enables just one cluster](reaching-a-blocking-marking.md) (the cluster containing $p$)
- [Siphons and traps](../../siphons-and-traps.md)
- [Live Petri nets mark every siphon initially](../../invariants-siphons-and-traps/live-nets-mark-every-siphon.md)
- [Semi-S-components are S-components in live bounded nets](semi-s-components-in-live-bounded-nets.md)

## Expansion

- For each place, show that some reachable marking attains the minimum in the formula.

## Sources

- J. Esparza, *Petri Nets*, Technical University of Munich, lecture notes of 18 June 2019, <https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf>, Theorem 5.3.13 (boundedness criterion) and Proposition 5.3.14 (exact place bounds), p. 114 (not read; unverified).
- Matěj Ošťádal, [*New look at some parts of free-choice Petri net theory*](https://www.itspy.cz/wp-content/uploads/2025/09/it_spy_2025_diplomova_prace_36.pdf), master's thesis, Palacký University Olomouc, 2025, §2.4, p. 4 (minimal siphons), Lemma 6, the convention following it and Definition 7, pp. 6–7, §4.2, Lemma 16 and Corollary 2, pp. 16–18 (sufficiency under strong connectivity only), §4.4, Corollary 4, p. 23 (necessity), and Appendix C, Theorem 30, pp. 39–40 (existence of a blocking marking, not the exact place bound).
