# Gabow–Tarjan scaling algorithm for weighted general matching

Gabow and Tarjan scale the edge costs bit by bit and, in each scale, find an approximately optimal matching with blossoms by a Hopcroft–Karp style phase structure. This solves weighted matching on general graphs with integer costs of magnitude at most $N$ in $O(\sqrt{n\,\alpha(n,n)\log n}\; m\log(nN))$ time.

**Theorem (Gabow and Tarjan, 1991).** Let $G = (V, E)$ be a finite undirected graph with $n = |V| \ge 2$ vertices and $m = |E| \ge 1$ edges, and let $c \colon E \to \mathbb{Z}$ be integer edge costs with $|c(e)| \le N$ for all $e$, where $N \ge 1$ is an integer. There is a deterministic algorithm that either reports that $G$ has no perfect matching or returns a perfect matching $M$ minimizing $c(M) = \sum_{e \in M} c(e)$, in time

$$
O\Big(\sqrt{n\,\alpha(n,n)\,\log n}\;\, m \log(nN)\Big)
$$

on a random-access machine with words of $O(\log(nN))$ bits, where $\alpha$ is the inverse Ackermann function. Within the same time bound the algorithm also computes a matching $M$ (not necessarily perfect) maximizing $c(M)$, that is, a maximum-weight matching.

## Expansion

The algorithm maintains a matching together with dual variables on vertices and on nested odd sets (blossoms) that satisfy the complementary slackness conditions of Edmonds' linear description of the perfect matching polytope approximately, up to an additive error of one unit per matched edge. It processes the costs in $O(\log(nN))$ scales, each time doubling the costs and adding the next bit, so that the previous solution is nearly optimal for the new costs. Within a scale, augmenting paths along eligible edges are found in phases as in the Hopcroft–Karp and Micali–Vazirani algorithms; the additive error bound limits how many phases are needed before the few remaining free vertices can be matched by single augmentations, and blossom bookkeeping with a disjoint-set structure contributes the factor $\alpha(n,n)$. The maximum-weight matching version reduces to the perfect matching version on a doubled graph.

Formalization needs the blossom LP duality for perfect matchings, the approximate complementary slackness invariant, the per-scale phase bound and the cost of the incremental tree/set merging used for blossoms.

Key unstated prerequisites needed before this node is ready for formalization:

- Edmonds' perfect matching polytope theorem and the resulting LP duality with blossom (odd-set) dual variables.
- $1$-feasibility (approximate complementary slackness) and the fact that a $1$-optimal perfect matching for costs scaled by $n+1$ is optimal for the original costs.
- Phase bound for shortest augmenting paths in general graphs via blossoms (as in Hopcroft–Karp and Micali–Vazirani).
- Union–find with path compression and union by rank, whose amortized cost is governed by $\alpha$.
- Reduction from maximum-weight matching to minimum-cost perfect matching on a graph with $2n$ vertices.

## Depends on

- [Inverse Ackermann function of Tarjan and van Leeuwen](../../data-structures/disjoint-sets-and-dynamic-trees/disjoint-set-data-structure/inverse-ackermann-tv-l.md)

## Proof depends on

- [Inverse Ackermann function of Tarjan and van Leeuwen](../../data-structures/disjoint-sets-and-dynamic-trees/disjoint-set-data-structure/inverse-ackermann-tv-l.md)
- [Edmonds' perfect matching polytope theorem](../../../GraphTheory/matchings-and-flows/matching-polytope/perfect-matching-polytope-eq.md)
- [Correctness and running time of Edmonds' cardinality blossom algorithm](../../../GraphTheory/matchings-and-flows/gallai-edmonds-structure-and-blossoms/edmonds-cardinality-blossom-algorithm.md)

## Sources

- H. N. Gabow and R. E. Tarjan, "Faster scaling algorithms for general graph matching problems", Journal of the ACM 38(4) (1991), 815–853, [https://doi.org/10.1145/115234.115366](https://doi.org/10.1145/115234.115366) (main result on minimum-cost perfect matching and maximum-weight matching with integer costs, as stated in the abstract and introduction).
