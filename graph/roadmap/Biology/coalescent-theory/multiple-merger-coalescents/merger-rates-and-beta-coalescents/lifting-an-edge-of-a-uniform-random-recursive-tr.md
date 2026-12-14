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

- [Set partitions](../../../../Combinatorics/set-partitions/README.md)
- [Recursive trees on partition blocks](recursive-tree-on-a-partition.md)

## Proof depends on

- [Number of recursive trees on partition blocks](number-of-recursive-trees-on-a-partition.md)
- [Counting recursive-tree reconstruction pairs](recursive-tree-reconstruction-count.md)

## Expansion

- Separate into result pages the exact characterization of lifting
  preimages, the joint probability for a specified merged block set and
  output tree (equation (156)), and the probability of a specified block
  merger.

## Sources

- N. Berestycki, *Recent progress in coalescent theory* (2009), <https://arxiv.org/abs/0909.3985>, Section 6.1.1, Definitions 6.2–6.3, Lemma 6.1 and equations (156)–(157).
- C. Goldschmidt and J. B. Martin, *Random recursive trees and the Bolthausen–Sznitman coalescent*, EJP 10 (2005), 718–745, <https://doi.org/10.1214/EJP.v10-265>, original attribution via Berestycki. The full finite preimage count is given above.
- N. Berestycki, *Recent progress in coalescent theory*, *Ensaios Matemáticos* 16 (2009), <https://doi.org/10.21711/217504322009/em161>. Section 1.1 and Section 6.1.1, Definitions 6.2–6.3 and the two paragraphs after Definition 6.2, Lemma 6.1 and its proof, equation (156), and the passage explaining equation (157); numbering as in <https://arxiv.org/abs/0909.3985>.
