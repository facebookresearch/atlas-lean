# Shoval–Alon Pareto optimality and archetype polytope theorem

This node covers the Pareto-front geometry theorem of O. Shoval, H. Sheftel, G. Shinar, Y. Hart, O. Ramote, A. Mayo, E. Dekel, K. Kavanagh, and U. Alon (2012) for multi-task evolutionary trait optimization. Suppose an organism's phenotype is a vector $v \in \mathbb{R}^d$, overall fitness $F(v) = G(P_1(v), \dots, P_k(v))$ is strictly increasing in $k$ task-performance functions $P_1, \dots, P_k$, and each performance function $P_i(v) = g_i(\|v - a_i\|_M)$ is a strictly decreasing function of a common positive-definite Euclidean (Mahalanobis) distance from a unique optimal *archetype* $a_i \in \mathbb{R}^d$. Then the Pareto-optimal set of phenotypes (those not simultaneously dominated on all $k$ tasks) is contained in—and for $k \le d + 1$ archetypes in general position equals—the $(k-1)$-dimensional convex polytope $\operatorname{conv}(a_1, \dots, a_k)$ spanned by the $k$ archetypes.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formal definitions of multi-objective Pareto dominance, Pareto front, and Euclidean/Mahalanobis performance landscapes $P_i(v) = g_i(\|v - a_i\|_M)$.
2. Proof via metric projection onto $\operatorname{conv}(a_1, \dots, a_k)$ that every point $v \notin \operatorname{conv}(a_1, \dots, a_k)$ is strictly Pareto-dominated by its orthogonal projection $\pi(v) \in \operatorname{conv}(a_1, \dots, a_k)$.
3. Proof that when $a_1, \dots, a_k$ are affinely independent, every point of $\operatorname{conv}(a_1, \dots, a_k)$ is Pareto-optimal (and extensions to task-specific quadratic forms).

## Sources

- O. Shoval, H. Sheftel, G. Shinar, Y. Hart, O. Ramote, A. Mayo, E. Dekel, K. Kavanagh, and U. Alon, "Evolutionary trade-offs, Pareto optimality, and the geometry of phenotype space", *Science* 336 (2012), 1157–1160.
- H. Sheftel, O. Shoval, A. Mayo, and U. Alon, "The geometry of the Pareto front in biological phenotype space", *Ecology and Evolution* 3 (2013), 1471–1483.
