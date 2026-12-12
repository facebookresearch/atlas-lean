# Kidney exchange compatibility graph

A kidney exchange pool is a directed graph on incompatible patient-donor pairs, with an arc when one pair's donor can give to another pair's patient; exchanges are vertex-disjoint cycles in this graph.

**Setting.** Let $P$ be a finite set of patient-donor pairs; in each pair the donor is willing to donate to the pair's own patient but is incompatible with that patient.

**Definition (Compatibility graph and exchanges).** The compatibility graph is the directed graph $G=(P,E)$ in which, for $i\neq j$, $(i,j)\in E$ exactly when the donor of pair $i$ is medically compatible with the patient of pair $j$; there are no loops. An exchange of length $\ell\ge2$ is a directed cycle $(i_1,\dots,i_\ell)$ of distinct pairs with $(i_t,i_{t+1})\in E$ for $1\le t<\ell$ and $(i_\ell,i_1)\in E$, in which the donor of $i_t$ gives to the patient of $i_{t+1}$, indices modulo $\ell$. For a size bound $k\in\{2,3,\dots\}\cup\{\infty\}$, an allocation is a set of pairwise vertex-disjoint exchanges, each of length at most $k$. Pairwise kidney exchange is the case $k=2$: equivalently, the undirected graph on $P$ with an edge $\{i,j\}$ whenever $(i,j)\in E$ and $(j,i)\in E$, with allocations being matchings.

**Conventions.** Compatibility is binary (blood type and tissue type) and pairs outside the chosen exchanges stay unmatched. In the model with strict preferences, each patient ranks compatible donors' kidneys together with an option $w$ of priority on the deceased-donor waiting list, and a chain ending at $w$ is a path rather than a cycle.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Roth, Sonmez and Unver, Kidney Exchange, The Quarterly Journal of Economics 119 (2004), 457-488](https://doi.org/10.1162/0033553041382157)
- [Roth, Sonmez and Unver, Pairwise kidney exchange, Journal of Economic Theory 125 (2005), 151-188](https://doi.org/10.1016/j.jet.2005.04.004)
