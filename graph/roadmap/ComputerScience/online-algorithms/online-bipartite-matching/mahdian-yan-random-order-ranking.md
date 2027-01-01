# Mahdian–Yan: RANKING under random arrivals is 0.696-competitive

Mahdian and Yan showed that when the online vertices of a bipartite graph arrive in uniformly random order, the RANKING algorithm finds in expectation a matching of at least $0.696$ times the maximum size, using strongly factor-revealing linear programs.

**Theorem (Mahdian and Yan, 2011).** Let $G = (U \cup V, E)$ be a finite bipartite graph, fixed in advance, with offline vertex set $U$ and online vertex set $V$. In the *random-order model*, the vertices of $V$ arrive in an order chosen uniformly at random among all $|V|!$ orders, each revealing its neighbours in $U$ on arrival. RANKING draws, independently of the arrival order, a uniformly random ranking (permutation) of $U$, and matches each arriving vertex to its unmatched neighbour of smallest rank, or leaves it unmatched if all its neighbours are matched. Let $\mathrm{OPT}(G)$ be the maximum size of a matching of $G$, and let $M$ be the matching produced. Then, for every such $G$,

$$
\mathbb{E}\,|M| \ge 0.696 \cdot \mathrm{OPT}(G),
$$

where the expectation is over the random arrival order and the random ranking.

## Expansion

Because both the ranking of $U$ and the arrival order of $V$ are uniformly random and independent, the process is symmetric in the two sides and can be analyzed through the relative ranks of the endpoints of a fixed maximum matching, which is perfect on those endpoints. The proof writes down, for each integer $k$, a linear program in variables describing the probability that the $i$-th ranked offline vertex is matched when its optimal partner has relative position $j$, with constraints derived from structural properties of RANKING (monotonicity and the alternating-path argument that an unmatched offline vertex forces its partner to be matched to a vertex of better rank). The *strongly factor-revealing* property is that the optimal value of the LP for any single $k$ is a valid lower bound on the competitive ratio for all instances, not merely in the limit $k \to \infty$; solving the LP for a suitable $k$ numerically gives the constant $0.696$.

A formal development needs the structural lemmas about RANKING, the reduction to the LP for fixed $k$ (by bucketing ranks into $k$ intervals), and a verified bound on the LP optimum.

Key unstated prerequisites needed before this node is ready for formalization:

- The RANKING algorithm for online bipartite matching and its basic monotonicity property under deletion of an offline vertex.
- The alternating-path lemma: if an offline vertex $u$ is unmatched, its optimal partner is matched to a vertex ranked before $u$.
- The reduction from the random-order process to a finite LP whose optimum lower-bounds the ratio for every instance, and a certified lower bound of $0.696$ on that optimum.

## Depends on

- [The RANKING algorithm](../ranking-and-adwords/ranking-algorithm.md)

## Proof depends on

- [The RANKING algorithm](../ranking-and-adwords/ranking-algorithm.md)

## Sources

- M. Mahdian and Q. Yan, "Online bipartite matching with random arrivals: an approach based on strongly factor-revealing LPs", *Proceedings of the 43rd Annual ACM Symposium on Theory of Computing* (STOC 2011), 597–606, [https://doi.org/10.1145/1993636.1993716](https://doi.org/10.1145/1993636.1993716) (main result, as stated in the abstract: RANKING is at least $0.696$-competitive in the random arrival model).
