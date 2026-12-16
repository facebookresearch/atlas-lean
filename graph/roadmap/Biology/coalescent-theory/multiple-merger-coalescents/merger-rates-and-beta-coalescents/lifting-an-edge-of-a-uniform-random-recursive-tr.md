# Uniformity after lifting an edge of a random recursive tree

Let $n\ge1$ and let $\pi=(B_1,\ldots,B_b)$ be a partition of $[n]$
into nonempty blocks, ordered by least element.
A recursive tree on these blocks is rooted at $B_1$ and every child's
block index is larger than its parent's. There are exactly $(b-1)!$
such trees; independently choosing the parent of $B_j$ uniformly among
$B_1,\ldots,B_{j-1}$, for $2\le j\le b$, gives their uniform law.

For $b\ge2$, sample such a tree and choose $J$ uniformly in
$\{2,\ldots,b\}$ independently of it; choose the edge from $B_J$ to
its parent. This is the precise meaning of a uniform edge conditional
on the tree. Lift it by deleting the entire subtree rooted at $B_J$
and adjoining all of that subtree's block labels to the parent label.
All other edges are retained. Conditional on the resulting coarser
partition $\pi'$, the resulting tree is uniform among recursive trees
on $\pi'$. If $b=1$, there is no edge to choose or lift, even when
$n>1$.

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md)
- [Recursive trees on partition blocks](recursive-tree-on-a-partition.md)

## Proof depends on

- [Number of recursive trees on partition blocks](number-of-recursive-trees-on-a-partition.md)
- [Counting recursive-tree reconstruction pairs](recursive-tree-reconstruction-count.md)

## Expansion

- Prove that choosing, independently for $2\le j\le b$, the parent of $B_j$ uniformly among $B_1,\ldots,B_{j-1}$ gives the uniform law on recursive trees on $\pi$ (Berestycki, 2009, §6.1.1, paragraph after Definition 6.2).
- Prove that, for a set $S$ of $k\ge2$ blocks of $\pi$ and a recursive tree $t'$ on the coarser partition $\pi_S$ that merges them, $\mathbb P(\pi'=\pi_S,\ T'=t')=(k-2)!/((b-1)!(b-1))$ (Berestycki, 2009, §6.1.1, proof of Lemma 6.1, eq. (156)).
- Prove that $\mathbb P(\pi'=\pi_S)=(k-2)!(b-k)!/((b-1)!(b-1))$ (Berestycki, 2009, §6.1.1, eq. (157)).

## Sources

- N. Berestycki, *Recent progress in coalescent theory* (2009), <https://arxiv.org/abs/0909.3985>, Section 6.1.1, Definitions 6.2–6.3, Lemma 6.1 and equations (156)–(157).
- C. Goldschmidt and J. B. Martin, *Random recursive trees and the Bolthausen–Sznitman coalescent*, EJP 10 (2005), 718–745, <https://doi.org/10.1214/EJP.v10-265>, original attribution via Berestycki. The full finite preimage count is given above.
