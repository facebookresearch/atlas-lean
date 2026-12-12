# Wiener's edge-contribution formula for trees

The Wiener index of a tree, the sum of all pairwise distances, equals the sum over its edges of the product of the numbers of vertices on the two sides of the edge.

Let $T=(V,E)$ be a finite tree with $n=|V|\ge1$ vertices, and let $d(u,v)$ be the number of edges on the unique path from $u$ to $v$. The Wiener index is

$$W(T)=\sum_{\{u,v\}\subseteq V,\ u\ne v} d(u,v),$$

the sum over unordered pairs of distinct vertices. For an edge $e\in E$ the forest $T-e$ has exactly two components; write $n_1(e)$ and $n_2(e)=n-n_1(e)$ for their numbers of vertices (the order of the two is irrelevant). Then

$$W(T)=\sum_{e\in E} n_1(e)\,n_2(e).$$

For $n=1$ both sides are $0$ (no pairs, no edges). Each summand satisfies $1\le n_1(e)\le n-1$, so every edge contributes at least $n-1$.

## Context

Undergraduate graph theory and chemical graph theory. Wiener introduced the path number of a paraffin's carbon skeleton (a tree, hydrogens suppressed) to correlate boiling points, and computed it bond by bond in exactly this way. For graphs with cycles the formula fails; its generalizations are the Szeged index and the cut method for partial cubes.

## Depends on

- [Wiener index of an induced subgraph](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/wiener-connectors/minimum-wiener-connector-wiener-index.md)

## Proof depends on

- [Wiener index of an induced subgraph](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/wiener-connectors/minimum-wiener-connector-wiener-index.md)

## Expansion

Write $W(T)=\sum_{\{u,v\}}\sum_{e\in E}[e\in P_{uv}]$ where $P_{uv}$ is the edge set of the unique $u$–$v$ path, and exchange the sums. An edge $e$ lies on $P_{uv}$ exactly when $u$ and $v$ lie in different components of $T-e$: if they were in the same component, that component contains a $u$–$v$ path avoiding $e$, which by uniqueness is $P_{uv}$; conversely, if they lie in different components every $u$–$v$ path uses $e$. Hence edge $e$ is counted by exactly $n_1(e)n_2(e)$ pairs. Lean ingredients: the distance in a tree as the length of the unique path, the two-component decomposition of $T-e$ with vertex counts summing to $n$, and a Fubini-type exchange of finite sums over pairs and edges.

## Sources

- Harry Wiener, *Structural Determination of Paraffin Boiling Points*, Journal of the American Chemical Society 69(1) (1947) 17–20. <https://doi.org/10.1021/ja01193a005>
- Roger C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak Mathematical Journal 26(2) (1976) 283–296. <https://doi.org/10.21136/cmj.1976.101401>
