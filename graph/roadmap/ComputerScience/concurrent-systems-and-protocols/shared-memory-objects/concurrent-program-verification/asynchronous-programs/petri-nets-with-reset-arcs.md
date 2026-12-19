# Petri nets with reset arcs

An initialized **reset net** has a finite nonempty set $S$ of places, a finite set $T$ of transitions disjoint from $S$, and an initial marking $m_0$. A marking is a vector in $\mathbb N^S$ of token counts, which may be zero. Each $t\in T$ has input and output multisets $I(t),O(t)\in\mathbb N^S$ and a set $Z(t)\subseteq S$ of places to reset.

At a marking $m$, transition $t$ can fire exactly when $m\ge I(t)$ componentwise. Firing subtracts $I(t)$, clears the remaining tokens at every place in $Z(t)$, then adds $O(t)$.

A marking is **reachable** if a finite sequence of firings, possibly empty, leads to it from $m_0$. A target is **coverable** if some reachable marking is at least the target in every coordinate. The net is **bounded** if its set of reachable markings is finite.

## Depends on

- [Place/transition Petri nets](../../../petri-nets/place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../petri-nets/reachability-set-and-reachability-graph.md)
- [Boundedness and safeness of Petri nets](../../../petri-nets/boundedness-and-safeness.md)

## Proof depends on

None.

## Sources

- Pierre Ganty and Rupak Majumdar, *Algorithmic Verification of Asynchronous Programs*, [arXiv:1011.0551v3](https://arxiv.org/abs/1011.0551v3) (2011), §5.1 (markings, firing sequences and decision problems) and §7.3, Definition 7.3 and the semantics following it (reset arcs). Journal edition: [ACM TOPLAS 34(1), Article 6, 2012](https://doi.org/10.1145/2160910.2160915) (not read; unverified).
