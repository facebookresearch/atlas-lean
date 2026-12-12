# A discriminative framework for clustering via similarity functions

Balcan, Blum and Vempala developed a discriminative theory of clustering, showing that natural properties of a similarity function relative to an unknown target clustering suffice to produce a short list of clusterings or a hierarchy containing a good approximation to the target.

**Theorem (Balcan–Blum–Vempala, 2008).** Let $S$ be a finite set of $n$ points with an unknown target clustering $C_1, \ldots, C_k$ and a symmetric similarity function $K : S \times S \to [-1, 1]$. Then:

1. (Strict separation) If every point is strictly more similar to all points of its own cluster than to any point of another cluster, then single linkage produces a hierarchical clustering (a tree) such that the target clustering is a pruning of it.
2. (Strong stability) If for all clusters $C_r \ne C_{r'}$ and all $A \subset C_r$, $A' \subseteq C_{r'}$ the average similarity between $A$ and $C_r \setminus A$ exceeds that between $A$ and $A'$, then average linkage produces a tree of which the target is a pruning.
3. (Average attraction) If for every point $x$ the average similarity of $x$ to its own cluster exceeds its average similarity to every other cluster by at least $\gamma > 0$, then there is an algorithm that, given $k$, $\gamma$, $\varepsilon$ and $\delta$, outputs with probability $1 - \delta$ a list of at most $k^{O(k/\gamma^2\cdot\log(1/\varepsilon))}$ clusterings, one of which is $\varepsilon$-close to the target, and lists of length exponential in $k/\gamma$ are necessary in general.

## Expansion

For strict separation, single linkage never merges two parts of different target clusters before both are complete clusters, since each point's nearest neighbour lies in its own cluster; so every target cluster appears as a node. Strong stability gives the analogous invariant for average linkage: a merge between parts of different clusters would contradict the average-similarity inequality for the merged sets. For average attraction, sample $O(\log(k/\varepsilon)/\gamma^2)$ points from each cluster by guessing labels of a small random sample; each point's average similarity to the sampled representatives approximates its average similarity to the clusters, so assigning points by these estimates gives an $\varepsilon$-close clustering, and enumerating the guesses produces the list. The lower bound uses explicit similarity functions with many clusterings satisfying the property.

Key unstated prerequisites needed before this node is ready for formalization:

- Properties of similarity functions relative to a target clustering (strict separation, strong stability, average attraction).
- Hierarchical linkage algorithms and prunings of trees.
- Sampling-based list clustering and its list-length lower bound.

## Depends on

- [The cost never increases along a run of Lloyd's algorithm](../k-means-clustering/antitone.md)

## Proof depends on

- [The cost never increases along a run of Lloyd's algorithm](../k-means-clustering/antitone.md)

## Sources

- M.-F. Balcan, A. Blum and S. Vempala, "A discriminative framework for clustering via similarity functions", Proceedings of the 40th ACM Symposium on Theory of Computing (STOC 2008), 671–680, [doi:10.1145/1374376.1374474](https://doi.org/10.1145/1374376.1374474) (main theorems on strict separation, stability and average attraction).
