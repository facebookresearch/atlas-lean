# Alon–Shapira: every monotone graph property is testable

Alon and Shapira proved that in the dense graph model every monotone graph property, closed under removing edges and vertices, has a one-sided tester whose number of queries depends only on the proximity parameter: sample a bounded number of vertices and check the property on the induced subgraph.

**Theorem (Alon and Shapira, 2008).** Graphs are finite, simple and labelled, with vertex set $[n] = \{1, \dots, n\}$, $n \ge 1$. A graph property $\mathcal{P}$ is a set of graphs closed under isomorphism; it is *monotone* if it is closed under deleting vertices and deleting edges. In the dense graph model a graph is accessed by queries "is $\{u, v\}$ an edge?", and a graph $G$ on $[n]$ is *$\varepsilon$-far* from $\mathcal{P}$ if $|E(G) \,\triangle\, E(G')| \gt \varepsilon n^2$ for every graph $G'$ on $[n]$ in $\mathcal{P}$; in particular, if $\mathcal{P}$ has no graph on $n$ vertices, every graph on $n$ vertices is $\varepsilon$-far from $\mathcal{P}$ for every $\varepsilon$. For every monotone $\mathcal{P}$ and every $\varepsilon \in (0, 1)$ there is an integer $q = q_{\mathcal{P}}(\varepsilon) \ge 1$, independent of $n$, such that the following tester is a one-sided tester for $\mathcal{P}$ with proximity parameter $\varepsilon$: if $n \ge q$, choose a set $Q$ of $q$ distinct vertices uniformly at random (sampling without replacement), query all pairs inside $Q$, and accept if and only if the induced subgraph $G[Q]$, relabelled to $[q]$, lies in $\mathcal{P}$; if $n \lt q$, query all pairs and accept if and only if $G \in \mathcal{P}$. It accepts every $G \in \mathcal{P}$ with probability $1$ and rejects every $G$ that is $\varepsilon$-far from $\mathcal{P}$ with probability at least $2/3$; it makes at most $\binom{q}{2}$ queries.

## Expansion

Acceptance of members is immediate: an induced subgraph of a graph in $\mathcal{P}$ is in $\mathcal{P}$ by closure under vertex deletion, and for $n \lt q$ the tester decides exactly. For rejection, Alon and Shapira show that a graph on $n \ge q$ vertices that is $\varepsilon$-far from $\mathcal{P}$ contains at least $\delta n^{f}$ copies (as not necessarily induced subgraphs) of some graph $F \notin \mathcal{P}$ on $f \le f_{\mathcal{P}}(\varepsilon)$ vertices, where $\delta = \delta_{\mathcal{P}}(\varepsilon) \gt 0$; a random set of $q$ vertices with $q$ large enough in terms of $f_{\mathcal{P}}(\varepsilon)$ and $\delta$ then contains such a copy with probability at least $2/3$, and the induced subgraph on it is not in $\mathcal{P}$ by monotonicity. The counting statement is proved with the strengthened regularity lemma of Alon, Fischer, Krivelevich and Szegedy, which gives a regular partition together with a refinement in which most pairs have densities close to those of the coarse partition. If few copies of every small forbidden graph existed, cleaning the graph according to the two partitions (removing edges between irregular, sparse or density-mismatched pairs and inside parts) would produce a graph in $\mathcal{P}$ after at most $\varepsilon n^2$ modifications, contradicting $\varepsilon$-farness; monotonicity is what allows the cleaning to use only deletions.

Key unstated prerequisites needed before this node is ready for formalization:

- The dense graph model, the distance convention $|E(G) \triangle E(G')| \gt \varepsilon n^2$, and one-sided testers.
- The strengthened regularity lemma of Alon, Fischer, Krivelevich and Szegedy and the associated counting and removal arguments.
- The Alon–Shapira counting lemma: an $\varepsilon$-far graph contains $\delta_{\mathcal{P}}(\varepsilon) n^{f}$ copies of some non-member $F$ on $f \le f_{\mathcal{P}}(\varepsilon)$ vertices.
- Sampling without replacement: a random $q$-subset contains a copy of $F$ with probability at least $2/3$ when there are $\delta n^{f}$ copies and $q$ is large enough.

## Depends on

- [Property testing in the dense graph model](dense-graph-property-testing-model.md)

## Proof depends on

- [Property testing in the dense graph model](dense-graph-property-testing-model.md)

## Sources

- N. Alon and A. Shapira, “Every Monotone Graph Property Is Testable”, *SIAM Journal on Computing* 38(2) (2008), 505–522, [doi:10.1137/050633445](https://doi.org/10.1137/050633445) (main theorem: one-sided testability of every monotone graph property with a number of queries depending only on $\varepsilon$).
- N. Alon, E. Fischer, M. Krivelevich and M. Szegedy, “Efficient Testing of Large Graphs”, *Combinatorica* 20(4) (2000), 451–476, [doi:10.1007/s004930070001](https://doi.org/10.1007/s004930070001) (the strengthened regularity lemma used in the proof).
