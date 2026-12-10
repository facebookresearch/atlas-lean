# Down-set graph size bound

The pattern graph built from time-series data rests on the down-set graph of a poset of extrema, which can be large. This page is about the number of vertices of the down-set graph of a finite nonempty poset whose incomparability graph is chordal, as it is for posets ordered by time intervals.

**Setting.** Let $(P,<)$ be a finite partially ordered set with $|P| \geq 1$ elements. A *down-set* (order ideal) of $P$ is a subset $A \subseteq P$ such that $a \in A$ and $b < a$ imply $b \in A$. The *down-set graph* of $P$ is the directed graph whose vertices are the down-sets of $P$, with an edge $A \to A'$ when $A \subsetneq A'$ and no down-set $A''$ satisfies $A \subsetneq A'' \subsetneq A'$; so its edges add one element. Two distinct elements $u, v$ are *incomparable* if neither $u < v$ nor $v < u$. The *incomparability graph* of $P$ is the undirected graph with vertex set $P$ and an edge between $u$ and $v$ whenever $u$ and $v$ are incomparable. A graph is *chordal* if every cycle of length at least four has a chord, an edge joining two vertices of the cycle that are not consecutive on it. An *antichain* of $P$ is a set of pairwise incomparable elements, and a *maximum antichain* is one of largest size.

**Proposition.** Let $(P,<)$ be a finite poset with at least one element. If the incomparability graph of $P$ is chordal and its maximum antichain has size $d$, the down-set graph has at most $2^d|P|$ vertices.

## Sources

- Bree Cummins, Tomas Gedeon, Shaun Harker and Konstantin Mischaikow, "Model Rejection and Parameter Reduction via Time Series", SIAM Journal on Applied Dynamical Systems 17 (2018), 1589–1616, <https://doi.org/10.1137/17m1134548>; numbering as in arXiv:1706.04234: Proposition 2.17.
