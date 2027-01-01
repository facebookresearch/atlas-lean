# Benjamini–Schramm–Shapira: minor-closed properties are testable

Benjamini, Schramm and Shapira proved that in the bounded-degree model every minor-closed graph property, such as planarity, is testable with a number of queries depending only on the proximity parameter, the degree bound and the property.

**Theorem (Benjamini, Schramm and Shapira, 2010).** Let $\mathcal{P}$ be a minor-closed graph property (a set of finite simple graphs closed under isomorphism and under deleting vertices, deleting edges and contracting edges) and let $d \ge 1$. Graphs on $[n]$, $n \ge 1$, of maximum degree at most $d$ are accessed by incidence-list queries, and $G$ is *$\varepsilon$-far* from $\mathcal{P}$ if more than $\varepsilon d n$ edge modifications are needed to turn $G$ into a graph in $\mathcal{P}$ of maximum degree at most $d$ (equivalently here, more than $\varepsilon d n$ edges must be deleted, since deleting the added edges of a closest member keeps it in $\mathcal{P}$); if $\mathcal{P}$ has no graph on $n$ vertices, every graph on $n$ vertices is $\varepsilon$-far. For every $\varepsilon \gt 0$ there are $q = q(\varepsilon, d, \mathcal{P})$, independent of $n$, and a randomized tester that makes at most $q$ queries, accepts every $G \in \mathcal{P}$ with probability at least $2/3$, and rejects every $G$ that is $\varepsilon$-far from $\mathcal{P}$ with probability at least $2/3$. In particular planarity, and more generally the exclusion of any fixed graph as a minor, is testable with query complexity independent of $n$.

## Expansion

Every minor-closed property other than the class of all graphs excludes some fixed graph $H$ as a minor, and graphs excluding $H$ have separators of size $O(\sqrt{n})$ (with the constant depending on $H$) by the separator theorem of Alon, Seymour and Thomas. Applying separators recursively shows that bounded-degree members of $\mathcal{P}$ are hyperfinite: deleting at most $\varepsilon d n$ edges splits them into components of size bounded by a function of $\varepsilon$, $d$ and $H$. The tester samples vertices and explores bounded-radius neighbourhoods to estimate the frequencies of local structures, and uses them to estimate how far $G$ is from $\mathcal{P}$ through a partition into constant-size pieces: compare the joint frequencies of piece types with those of members of $\mathcal P$. The separation argument must distinguish graphs far from the property even when each individual piece belongs to it, and must also cover graphs without the required decompositions. If $\mathcal{P}$ is the class of all graphs, accepting without queries suffices.

Key unstated prerequisites needed before this node is ready for formalization:

- Graph minors, minor-closed properties, and the existence of an excluded minor for every proper minor-closed property.
- The separator theorem for graphs excluding a fixed minor and the resulting hyperfiniteness of bounded-degree members of $\mathcal{P}$.
- Estimation of local neighbourhood statistics by sampling and the reduction from distance to $\mathcal{P}$ to these statistics.
- The bounded-degree testing model with the distance convention above.

## Depends on

- [Bounded-degree graph property testing model](bounded-degree-graph-property-testing-model.md)
- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Proof depends on

- [Bounded-degree graph property testing model](bounded-degree-graph-property-testing-model.md)
- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Sources

- I. Benjamini, O. Schramm and A. Shapira, “Every minor-closed property of sparse graphs is testable”, *Advances in Mathematics* 223(6) (2010), 2200–2218, [doi:10.1016/j.aim.2009.10.018](https://doi.org/10.1016/j.aim.2009.10.018) (main theorem: testability of minor-closed properties in the bounded-degree model).
