# Chazelle–Rubinfeld–Trevisan: approximating MST weight in sublinear time

Chazelle, Rubinfeld and Trevisan showed that the weight of a minimum spanning tree of a connected graph of maximum degree $d$ with integer weights in $\{1, \dots, w\}$ can be approximated within $1 \pm \varepsilon$ in time $O(dw\varepsilon^{-2}\log(dw/\varepsilon))$, independent of the number of vertices.

**Theorem (Chazelle–Rubinfeld–Trevisan, 2005).** Let $G$ be a connected undirected graph on $n \ge 2$ vertices, with $n$ known, maximum degree at most $d \ge 1$ and edge weights in $\{1, 2, \dots, w\}$ for an integer $w \ge 1$, accessed by sampling a uniformly random vertex, by degree queries and by queries returning the $i$-th neighbour of a vertex together with the weight of that edge; let $M$ be the weight of a minimum spanning tree. For every $\varepsilon \in (0, 1/2)$ there is a randomized algorithm running in time

$$
O\Bigl(d\, w\, \varepsilon^{-2} \log \frac{d w}{\varepsilon}\Bigr)
$$

that outputs $\hat M$ with $(1 - \varepsilon) M \le \hat M \le (1 + \varepsilon) M$ with probability at least $3/4$. (For $w = 1$ the answer is exactly $n - 1$; the bound is an upper bound, and the source's complementary lower bound, which holds only in a nondegenerate range of $n$, $d$, $w$ and $\varepsilon$, is not stated here.)

## Expansion

For $1 \le i \le w$ let $c_i$ be the number of connected components of the subgraph $G_i$ with all vertices of $G$ and the edges of weight at most $i$, so $c_w = 1$. Running Kruskal's algorithm by increasing weight, the minimum spanning tree contains exactly $c_{i-1} - c_i$ edges of weight $i$ (with $c_0 = n$), hence

$$
M = \sum_{i=1}^{w} i\,(c_{i-1} - c_i) = n - w + \sum_{i=1}^{w-1} c_i .
$$

Each $c_i$ is estimated with additive error about $\varepsilon n / w$ by sampling vertices $u$ and estimating $\sum_u 1/|C_i(u)|$, where $C_i(u)$ is the component of $u$ in $G_i$: from a sampled vertex the algorithm explores $C_i(u)$ by breadth-first search, stopping after a random number of steps drawn from a distribution chosen so that the output is an unbiased, bounded estimator of $1/|C_i(u)|$ truncated at size about $w/\varepsilon$. Since $M \ge n - 1$, summing the $w - 1$ estimates gives relative error $\varepsilon$; the degree bound controls the cost of each exploration.

Key unstated prerequisites needed before this node is ready for formalization:

- The component-count identity $M = n - w + \sum_{i < w} c_i$, from Kruskal's algorithm.
- Estimating the number of connected components of a bounded-degree graph by sampling vertices and truncated exploration.
- Chebyshev or Chernoff bounds for the sum of the independent component-count estimators.

## Depends on

- [Bounded-degree graph property testing model](../../property-testing-of-graphs-and-functions/bounded-degree-graph-property-testing-model.md)

## Proof depends on

- [Bounded-degree graph property testing model](../../property-testing-of-graphs-and-functions/bounded-degree-graph-property-testing-model.md)
- [Kruskal's algorithm gives a minimum spanning forest](../../../graph-algorithms/spanning-trees-flows-matchings/kruskal-s-algorithm/kruskal-minimal.md)

## Sources

- B. Chazelle, R. Rubinfeld and L. Trevisan, “Approximating the Minimum Spanning Tree Weight in Sublinear Time”, *SIAM Journal on Computing* 34(6) (2005), 1370–1379, [doi:10.1137/s0097539702403244](https://doi.org/10.1137/s0097539702403244) (main theorems).
