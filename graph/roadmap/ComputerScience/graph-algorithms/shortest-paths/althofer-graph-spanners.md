# Althöfer–Das–Dobkin–Joseph–Soares theorem: sparse greedy $(2t + 1)$-spanners

Every connected undirected graph on $n \ge 2$ vertices with positive edge weights contains a sparse $(2t + 1)$-spanner with fewer than $n \lceil n^{1/t} \rceil$ edges and total weight strictly less than $(1 + n/(2t))\,w(\mathrm{MST}(G))$, constructed by a Kruskal-style greedy algorithm.

**Theorem (Althöfer, Das, Dobkin, Joseph, and Soares, 1993, Theorem 1).** Let $G = (V, E, w)$ be a connected undirected graph on $n \ge 2$ vertices with strictly positive real edge weights $w : E \to \mathbb{R}_{> 0}$, and let $t \ge 1$ be an integer. Consider the greedy spanner $H \subseteq G$ obtained by sorting the edges of $G$ in non-decreasing order of weight and inserting each edge $e = (u, v)$ into $H$ if and only if $d_H(u, v) > (2t + 1) w(e)$. Then:

1. (**Stretch**) For all $u, v \in V$, $d_G(u, v) \le d_H(u, v) \le (2t + 1) \, d_G(u, v)$.
2. (**Sparsity**) Every simple cycle in $H$ has more than $2t + 1$ edges (so the girth of $H$ exceeds $2t + 1$), and consequently $|E(H)| < n \lceil n^{1/t} \rceil$.
3. (**Lightness**) The total weight of $H$ satisfies $w(H) < \left(1 + \frac{n}{2t}\right) w(\mathrm{MST}(G))$.

## Depends on

- [Weighted Dist](../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/weighted-distance/weighted-dist.md)
- [Prim's tree is a minimum spanning tree](../../approximation-algorithms/double-tree-approximation-for-metric-tsp/prim-tree-is-minimum-spanning-tree.md)

## Proof depends on

None.

## Expansion

Add planned prerequisite pages for undirected graph girth and the Moore bound (any $n$-vertex undirected graph of girth greater than $2t + 1$ has fewer than $n \lceil n^{1/t} \rceil$ edges, proved by pruning vertices of degree $< \lceil n^{1/t} \rceil$ and counting disjoint BFS layers up to depth $t$). Prove the three clauses of Althöfer et al. (1993, Section 2, Theorem 1) for connected $G$ on $n \ge 2$ vertices with $w > 0$: (1) every rejected edge $e = (u, v)$ already has a path in $H$ of length at most $(2t + 1) w(e)$, so every $G$-shortest path stretches by at most $2t + 1$; (2) if $H$ contained a cycle $C$ of length $\le 2t + 1$, its heaviest edge $e$ was processed last when the remaining edges of $C$ already formed a path of weight $\le 2t \cdot w(e) < (2t + 1) w(e)$, contradicting the greedy insertion rule, so girth $> 2t + 1$ and the Moore bound gives $|E(H)| < n \lceil n^{1/t} \rceil$; and (3) to bound $w(H)$, note first that $H$ contains an MST $T$ of $G$, and for each vertex $v \in V$ consider the planar graph formed by $T$ together with the non-$T$ edges of $H$ incident to $v$: any two adjacent edges around $v$ bound a face whose cycle in $H$ has length $> 2t + 1$, bounding the sum of non-$T$ edge weights incident to $v$ by $w(T) / t$; summing over all $n$ vertices counts each non-$T$ edge twice and gives $w(H \setminus T) < \frac{n}{2t} w(T)$, hence $w(H) < (1 + \frac{n}{2t}) w(\mathrm{MST}(G))$.

## Sources

- I. Althöfer, G. Das, D. Dobkin, D. Joseph, and J. Soares, "On sparse spanners of weighted graphs", *Discrete & Computational Geometry* 9(1) (1993), 81–100, Introduction and Section 2 (Theorem 1).
