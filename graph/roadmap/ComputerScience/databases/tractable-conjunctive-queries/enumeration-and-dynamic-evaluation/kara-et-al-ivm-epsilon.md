# Kara-Nikolic-Olteanu-Zhang: trade-offs for maintaining hierarchical queries

For hierarchical conjunctive queries with arbitrary free variables, a heavy/light partition of values governed by a parameter epsilon trades preprocessing time, amortized update time and enumeration delay, beyond the q-hierarchical case, with a matching conditional lower bound for delta1-hierarchical queries.

**Theorem (Kara, Nikolic, Olteanu and Zhang, 2023).** Let $Q$ be a hierarchical conjunctive query with arbitrary free variables, containing at least one atom with nonempty schema. A *variable order* for $Q$ is a rooted forest with one node per variable such that the variables of each atom lie on a root-to-leaf path, together with a map $\mathrm{dep}_\omega$ sending each variable $X$ to the set of its ancestors on which variables in the subtree $\omega_X$ depend (two variables depend on each other if they occur in a common atom); it is *free-top* if no bound variable is an ancestor of a free variable, and $\mathrm{atoms}(\omega_X)$ are the atoms placed below $X$. With $\rho^*$ the fractional edge cover number, the *static width* is $w(Q) = \min_{\omega \text{ free-top}} \max_{X} \rho^*(\{X\} \cup \mathrm{dep}_\omega(X))$ and the *dynamic width* is $\delta(Q) = \min_{\omega \text{ free-top}} \max_{X} \max_{R(\mathbf Y) \in \mathrm{atoms}(\omega_X)} \rho^*((\{X\} \cup \mathrm{dep}_\omega(X)) \setminus \mathbf Y)$; for hierarchical queries $\delta \in \{w - 1, w\}$. Let $N$ be the current database size; a single-tuple update is an insertion or deletion of one tuple. For every $\varepsilon \in [0, 1]$:

1. (Theorem 2.1) the result of $Q$ can be enumerated with delay $O(N^{1-\varepsilon})$ after preprocessing time $O(N^{1 + (w-1)\varepsilon})$;
2. (Theorem 3.1) moreover the data structure can be maintained under single-tuple updates in amortized time $O(N^{\delta\varepsilon})$ per update, keeping the same delay, where amortized means that for every update sequence the total time of the updates, including rebalancing steps triggered when $N$ changes by a constant factor, averaged over the sequence, is $O(N^{\delta\varepsilon})$;
3. (Proposition 8.1) call $Q$ *$\delta_1$-hierarchical* if $1$ is the least $i$ such that for each bound variable $X$ and atom $R(\mathbf Y)$ of $X$ there are $i$ atoms whose schemas together with $\mathbf Y$ contain all free variables of the atoms of $X$ (equivalently, $\delta(Q) = 1$); if $Q$ is $\delta_1$-hierarchical and has no repeated relation symbols, then for every $\gamma > 0$ there is no algorithm maintaining $Q$ with arbitrary preprocessing time, $O(N^{1/2 - \gamma})$ amortized update time and $O(N^{1/2 - \gamma})$ enumeration delay, unless the Online Matrix-Vector Multiplication conjecture fails. Item 2 with $\varepsilon = 1/2$ meets this bound.

## Expansion

Values of each variable are partitioned, relation by relation, into heavy and light parts with threshold $\theta = N^{\varepsilon}$, with slack (heavy parts have degree at least $\theta / 2$, light parts below $3\theta / 2$) so that partitions remain valid between rebalancing steps. For light values the algorithm materializes the query result partially through view trees along a free-top variable order, at cost governed by the static width; for heavy values, of which there are at most $N^{1-\varepsilon}$, it stores enough to enumerate on the fly with delay $O(N^{1-\varepsilon})$. An update propagates through the view trees at cost governed by the dynamic width; minor rebalancing moves values between heavy and light parts and major rebalancing recomputes the structure when $N$ doubles or halves, and these costs are amortized over the updates causing them. The q-hierarchical endpoint (linear preprocessing, constant update time and delay) is on main; the lower bound reduces Online Matrix-Vector Multiplication to the maintenance of $\delta_1$-hierarchical queries, the absence of repeated relation symbols being needed for the encoding.

Key unstated prerequisites needed before this node is ready for formalization:

- Variable orders, free-top orders, fractional edge covers, and the static and dynamic widths of hierarchical queries.
- Heavy/light partitioning with slack, view trees, and minor and major rebalancing for amortized bounds.
- The Online Matrix-Vector Multiplication conjecture and the conditional lower bound for $\delta_1$-hierarchical queries.

## Depends on

- [Hierarchical conjunctive queries](../../probabilistic-databases/hierarchical-conjunctive-queries.md)
- [Enumeration with linear preprocessing and constant delay](enumeration-with-linear-preprocessing-and-constant-delay.md)

## Proof depends on

- [Q-hierarchical conjunctive queries can be maintained under updates](q-hierarchical-cqs-can-be-maintained-under-updates.md)
- [Hierarchical conjunctive queries](../../probabilistic-databases/hierarchical-conjunctive-queries.md)
- [Enumeration with linear preprocessing and constant delay](enumeration-with-linear-preprocessing-and-constant-delay.md)

## Sources

- A. Kara, M. Nikolic, D. Olteanu and H. Zhang, "Trade-offs in static and dynamic evaluation of hierarchical queries", Logical Methods in Computer Science 19(3) (2023), Paper 11, [doi:10.46298/lmcs-19(3:11)2023](https://doi.org/10.46298/lmcs-19%283:11%292023) (Theorem 2.1 (static trade-off), Theorem 3.1 (dynamic trade-off) and Section 8 (OMv-conditional optimality)).
