# Peng's Õ(m) approximate undirected maximum flow

Peng showed that in an undirected capacitated graph with $m$ edges, a flow of value at least $(1 - \varepsilon)$ times the maximum $s$-$t$ flow can be computed in time $O(m \cdot \mathrm{polylog}(n) \cdot \mathrm{poly}(1/\varepsilon))$, by recursively building congestion approximators from oblivious routings.

**Theorem (Peng, 2016).** There are absolute constants $c_1, c_2$ and a randomized algorithm with the following property. Given an undirected graph $G = (V, E)$ with $n$ vertices, $m$ edges and positive edge capacities whose ratio of largest to smallest is at most $n^{O(1)}$, two distinct vertices $s, t$, and $\varepsilon \in (0, 1)$, it returns, with probability at least $1 - 1/n$, a feasible $s$-$t$ flow of value at least $(1 - \varepsilon)\,F^{\ast}$ and an $s$-$t$ cut of capacity at most $(1 + \varepsilon)\,F^{\ast}$, where $F^{\ast}$ is the maximum $s$-$t$ flow value, in time $O\big(m\, (\log n)^{c_1}\, \varepsilon^{-c_2}\big)$.

## Expansion

Sherman's framework reduces approximate undirected maximum flow to the construction of an $\alpha$-congestion approximator $R$, a linear operator such that $\lVert R d \rVert_{\infty}$ approximates within a factor $\alpha$ the minimum congestion of routing any demand vector $d$, plus about $\alpha^2 \varepsilon^{-3}$ gradient steps on a smoothed objective, each costing one multiplication by $R$ and $R^{\mathsf T}$. Räcke-type tree-based oblivious routings give such approximators but are expensive to build. Peng's contribution is a recursion: a graph is reduced via Madry's $j$-tree construction to a much smaller core, a congestion approximator for the core is built recursively, and the approximate maximum flow routine itself, run on the smaller instances, is used inside the construction. The recursion depth is $O(\log n / \log \log n)$ and the losses multiply to a polylogarithmic factor.

A formalization proceeds through Sherman's gradient-descent lemma, the $j$-tree ultra-sparsification lemma, and the recursion analysis.

Key unstated prerequisites needed before this node is ready for formalization:

- The max-flow min-cut theorem and the duality between congestion of routing a demand and cut capacities.
- Congestion approximators and Sherman's smoothed-gradient algorithm that converts an $\alpha$-approximator into a $(1 - \varepsilon)$-approximate maximum flow.
- Madry's $j$-trees: every graph is approximated in the cut sense by a convex combination of few $j$-trees, computable in near-linear time.
- Composition of oblivious routings and congestion approximators across graph reductions, with multiplicative loss bounds.

## Depends on

- [Edmonds-Karp computes a maximum flow and a minimum cut](../spanning-trees-flows-matchings/edmonds-karp-algorithm/edmonds-karp-max-flow-min-cut.md)

## Proof depends on

- [Edmonds-Karp computes a maximum flow and a minimum cut](../spanning-trees-flows-matchings/edmonds-karp-algorithm/edmonds-karp-max-flow-min-cut.md)
- [Weak max-flow min-cut duality](../spanning-trees-flows-matchings/edmonds-karp-algorithm/flow-value-le-cut-capacity.md)

## Sources

- R. Peng, "Approximate undirected maximum flows in $O(m\,\mathrm{polylog}(n))$ time", Proceedings of the Twenty-Seventh Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2016), 1862–1867, [https://doi.org/10.1137/1.9781611974331.ch130](https://doi.org/10.1137/1.9781611974331.ch130) (main result, as stated in the abstract).
