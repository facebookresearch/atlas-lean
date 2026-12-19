# Uno-Yagiura enumeration of common intervals of two permutations

All common intervals of two permutations, the sets of genes that appear contiguously in both orders, can be enumerated in time linear in the length plus the number of intervals reported.

Let $\pi,\sigma$ be permutations of $[n]$. A set $I\subseteq[n]$ with $\lvert I\rvert\ge2$ is a common interval if its elements occupy consecutive positions in both $\pi$ and $\sigma$; let $K$ be the number of common intervals. After relabelling so that $\sigma$ is the identity, $I=\{\pi_i,\dots,\pi_j\}$ is common exactly when $\max I-\min I=j-i$.

**Theorem (Uno–Yagiura, 2000).** Under the hypotheses above, all common intervals of $\pi$ and $\sigma$ can be listed in time

$$
O(n+K),
$$

which is optimal since the output has size $K$; the algorithm scans right endpoints and discards candidate left endpoints by a potential argument on $\max-\min-(j-i)\ge0$.

## Depends on

- [Permutation of 1, …, n as a list of integers](../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/uvalid.md)

## Proof depends on

- [Permutation of 1, …, n as a list of integers](../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/uvalid.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Common intervals as gene clusters conserved in two genomes.
2. Reduction to intervals of one permutation with max-min equal to length.
3. Output-sensitive O(n+K) algorithm and correctness.

## Sources

- [T. Uno and M. Yagiura, *Fast Algorithms to Enumerate All Common Intervals of Two Permutations*, Algorithmica (2000)](https://doi.org/10.1007/s004539910014)
