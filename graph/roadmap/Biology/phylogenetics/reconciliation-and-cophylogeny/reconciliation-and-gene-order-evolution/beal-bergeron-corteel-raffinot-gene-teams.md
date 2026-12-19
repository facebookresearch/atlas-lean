# Beal-Bergeron-Corteel-Raffinot algorithmic theory of gene teams

Gene teams, maximal sets of genes that form chains with bounded gaps on every chromosome, partition the genes uniquely, and all teams of two chromosomes with n genes can be computed in O(n log^2 n) time.

Let $C_1,\dots,C_m$ be chromosomes, each assigning distinct real positions to a common set of $n$ genes, and fix $\delta>0$. A set $X$ of genes is a $\delta$-chain on $C_j$ if, listing its positions on $C_j$ in increasing order, consecutive positions differ by at most $\delta$; a $\delta$-team is a maximal set that is a $\delta$-chain on every $C_j$.

**Theorem (Béal–Bergeron–Corteel–Raffinot, 2004).** Under the hypotheses above, the $\delta$-teams form a partition of the gene set, and for $m=2$ they can be computed in $O(n\log^2 n)$ time, and for general $m$ in $O(mn\log^2 n)$ time:

$$
\text{teams}_\delta(C_1,\dots,C_m)\ \text{is a partition, computable in }O(m\,n\log^2 n)\ \text{time}.
$$

The algorithm refines a partition by splitting any part that violates the gap condition on some chromosome, always processing the smaller resulting part, which yields the logarithmic factors.

## Depends on

None.

## Proof depends on

- [Permutation of 1, …, n as a list of integers](../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/uvalid.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of delta-chains and gene teams as a canonical partition.
2. Partition refinement: splitting sets that violate the gap condition in some chromosome.
3. Divide-and-conquer with smaller-half splitting yielding O(n log^2 n).

## Sources

- [M.-P. Beal, A. Bergeron, S. Corteel and M. Raffinot, *An algorithmic view of gene teams*, Theoretical Computer Science (2004)](https://doi.org/10.1016/j.tcs.2004.02.036)
