# Hardness of extended tree metrics on multilabelled trees and tree shapes

**Metric extension.** A MUL-tree is a rooted tree whose leaves are labelled by a multiset $M$ of size $m$ over a set $X$; a phylogenetic tree is the case without repeated labels, and a *tree shape* the case where all labels coincide. Given a metric $d$ on phylogenetic trees, its extension to two MUL-trees $T_1, T_2$ with leaf multiset $M$ is

$$
d^*(T_1, T_2) = \min\ d(T_1^*, T_2^*),
$$

the minimum over all ways of bijectively relabelling the leaves by $\{1, \dots, m\}$ such that leaves of $T_1$ and of $T_2$ carrying the same element of $X$ receive the same subset of $\{1, \dots, m\}$; $d^*$ is a metric on MUL-trees. For tree shapes on $n$ leaves this is a minimum over all leaf labellings of both trees.

**Metrics.** The path-difference distance is $d_{path}(T_1, T_2) = \sum_{i,j} |\ell_{T_1}(i,j) - \ell_{T_2}(i,j)|$ with $\ell_T(i,j)$ the length of the path from $i$ to $j$: the sum of its edge weights when the tree is edge-weighted, and the number of its edges when all weights are $1$; the Robinson–Foulds distance $d_{RF}$ counts clusters present in exactly one tree.

**Theorem.**

1. For two edge-weighted tree shapes $T_1, T_2$ of the same size and a bound $k$, deciding whether $d^*_{path}(T_1, T_2) \le k$ is NP-complete, even when both are binary. The reduction uses edge weights $1$, $10$ and $10.5$ (plus resolving caterpillars of height $\epsilon$ in the binary case), so the hardness is for weighted shapes; the unweighted case is not covered.
2. Consequently, given a bound $B$, deciding whether some permutation $\psi$ has $\sum_{i,j} P_{ij} Q_{\psi(i)\psi(j)} \le B$ (the decision version of the quadratic assignment problem) is NP-complete when $P$ is the Robinson similarity matrix $P_{ij} = -\ell_T(i,j)$ of one edge-weighted tree shape and $Q$ is the Robinson dissimilarity matrix $Q_{ij} = \ell_{T'}(i,j)$ of another.
3. Deciding whether $d^*_{RF}(T_1, T_2) \le k$ for two tree shapes of the same size is NP-complete, even if both have height at most $3$, and also when both are binary. For binary tree shapes of size $sz$,

$$
d^*_{RF}(T_1, T_2) = 4\,sz(T_1) - 2 - 2\mu(T_1, T_2),
$$

   where $\mu(T_1, T_2)$ is the size of a maximum *consistent cluster matching*: a set of vertex pairs $(v_1, v_2)$, $v_i \in V(T_i)$, whose subtrees have equal leaf counts, with $v_1, v_1'$ incomparable iff $v_2, v_2'$ are (so ancestry is preserved). For three tree shapes $|V(T_2)| + \mu(T_1, T_3) \ge \mu(T_1, T_2) + \mu(T_2, T_3)$.
4. Deciding $d^*_{RF}(T_1, T_2) \le k$ for tree shapes of size $n$ is fixed-parameter tractable in $k$, in time $O(2^{k \log(2k+1)} n^3)$.
5. Deciding whether three unlabelled tree shapes of the same size and unbounded degree have an unlabelled maximum agreement subtree with at least $k$ leaves ($\mathrm{uMAST} \ge k$) is NP-complete; for a constant number of shapes the problem is fixed-parameter tractable in the maximum degree.

Since tree shapes are special MUL-trees, the same hardness holds for the extensions of $d_{path}$ and $d_{RF}$ to arbitrary MUL-trees.

## Expansion

For $d_{path}$, hardness (in the strong sense) is by reduction from Unrestricted Partition, itself strongly NP-complete by reduction from 3-Partition: one edge-weighted tree shape encodes the integers $a_i$ as stars of $a_i$ leaves on edges of weight $10$, the other has $m$ stars of $S = (\sum_i a_i)/m$ leaves on edges of weight $10.5$, and $d^*_{path} \ge N(N-1)$, $N=\sum_i a_i$ (the source writes $\binom{N}{2}$, which counts unordered pairs), with equality iff the $a_i$ split into groups of sum $S$ (Lemma 3.1). Item 2 does not follow by reading $d^*_{path}$ as a quadratic assignment, since $d^*_{path}$ sums absolute differences while $\sum_{i,j} P_{ij} Q_{\psi(i)\psi(j)}$ is bilinear. Instead, because $\sum_{i,j}\ell_T(i,j)^2$ and $\sum_{i,j}\ell_{T'}(\psi(i),\psi(j))^2$ do not depend on $\psi$, minimizing $\sum_{i,j} P_{ij} Q_{\psi(i)\psi(j)}$ with $P_{ij} = -\ell_T(i,j)$ and $Q_{ij} = \ell_{T'}(i,j)$ is the same as minimizing $\sum_{i,j}(\ell_T(i,j) - \ell_{T'}(\psi(i),\psi(j)))^2$, and for the same two shapes this squared sum is at least $N(N-1)$, $N = \sum_i a_i$, with equality iff the instance is a yes-instance. For $d_{RF}$, labelling both shapes so as to share as many clusters as possible is exactly a maximum consistent cluster matching, which yields the formula; hardness of computing $\mu$ comes from a reduction from Dominating Set, and the FPT algorithm is a bounded search tree over the at most $k$ clusters left unmatched. The agreement-subtree result reduces from Restricted 3D-Matching.

## Sources

- M. Lafond, N. El-Mabrouk, K. T. Huber, V. Moulton, "The complexity of comparing multiply-labelled trees by extending phylogenetic-tree metrics", *Theoretical Computer Science* 760 (2019) 15–34, <https://doi.org/10.1016/j.tcs.2018.08.006>. Read in arXiv:1803.05866 (2018), <https://doi.org/10.48550/arXiv.1803.05866>, whose numbering the locators follow: Section 1 (metric extension $d^*$), Section 3 (path-difference, Theorem 3.2), Section 4 (Theorem 4.1, quadratic assignment), Section 5 (consistent cluster matchings, Corollaries 5.3–5.4, Theorems 5.5, 5.6 and 5.9), Section 6 (Theorem 6.1, unlabelled MAST).
