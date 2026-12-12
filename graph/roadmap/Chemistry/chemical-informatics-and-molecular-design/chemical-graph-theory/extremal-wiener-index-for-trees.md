# Entringer–Jackson–Snyder extremal Wiener index theorem for trees

Among trees with $n$ vertices the Wiener index lies between $(n-1)^2$ and $\binom{n+1}{3}$; the star is the unique minimizer and the path the unique maximizer, up to isomorphism.

Let $T$ be a tree on $n\ge1$ vertices with Wiener index $W(T)=\sum_{\{u,v\}}d(u,v)$, the sum over unordered pairs of distinct vertices of the path distance. Let $S_n=K_{1,n-1}$ be the star and $P_n$ the path on $n$ vertices. Then

$$(n-1)^2=W(S_n)\le W(T)\le W(P_n)=\binom{n+1}{3}=\frac{(n-1)n(n+1)}{6}.$$

For $n\ge4$, equality on the left holds if and only if $T\cong S_n$, and equality on the right if and only if $T\cong P_n$. For $n\le3$ there is exactly one tree up to isomorphism ($S_n\cong P_n$) and both bounds are equalities ($0,1,4$ for $n=1,2,3$).

## Context

Undergraduate. In chemistry, branching lowers the Wiener index: the linear alkane maximizes and the most compact skeleton minimizes it among isomers, matching the boiling-point trend that motivated the index. Entringer, Jackson and Snyder prove these bounds as part of a systematic study of total distance in graphs.

## Depends on

- [Wiener index of an induced subgraph](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/wiener-connectors/minimum-wiener-connector-wiener-index.md)

## Proof depends on

- [Wiener index of an induced subgraph](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/wiener-connectors/minimum-wiener-connector-wiener-index.md)
- [Wiener's edge-contribution formula for trees](wiener-edge-contribution-formula-for-trees.md)

## Expansion

Lower bound: by the edge-contribution formula $W(T)=\sum_e n_1(e)n_2(e)$ with $n_1+n_2=n$ and $1\le n_1\le n-1$, so $n_1n_2\ge n-1$ with equality iff one side is a single vertex, i.e. $e$ is pendant. Hence $W(T)\ge(n-1)^2$, with equality iff every edge is pendant; for $n\ge3$ this forces $T\cong S_n$ (two non-leaves would be joined by a path containing a non-pendant edge). Upper bound, by induction on $n$: remove a leaf $v$; then $W(T)=W(T-v)+\sum_{u\ne v}d(v,u)$. If $d_1\le\dots\le d_{n-1}$ are the distances from $v$, every value $1,\dots,d_i-1$ is attained on the path to a vertex at distance $d_i$, so at least $d_i-1$ vertices are strictly closer, hence $d_i-1\le i-1$ and $\sum d_i\le\binom n2$. By induction $W(T)\le\binom{n}{3}+\binom n2=\binom{n+1}3$; equality forces $d_i=i$ for all $i$ (a path starting at $v$ through all vertices) so $T\cong P_n$. For $P_n$ the edge contributions are $k(n-k)$, $k=1,\dots,n-1$, summing to $\binom{n+1}3$. Lean ingredients: the edge-contribution formula, existence of a leaf in a tree with $n\ge2$, and isomorphism characterizations of stars and paths.

## Sources

- Roger C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak Mathematical Journal 26(2) (1976) 283–296. <https://doi.org/10.21136/cmj.1976.101401>
- Harry Wiener, *Structural Determination of Paraffin Boiling Points*, Journal of the American Chemical Society 69(1) (1947) 17–20. <https://doi.org/10.1021/ja01193a005>
