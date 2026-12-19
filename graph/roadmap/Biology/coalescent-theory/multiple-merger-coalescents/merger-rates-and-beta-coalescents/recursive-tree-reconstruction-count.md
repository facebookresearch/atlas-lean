# Counting recursive-tree reconstruction pairs

Let $n\ge1$, and let $\pi=(B_1,\ldots,B_b)$ be a
[partition of $[n]=\{1,\ldots,n\}$](../../../../SetTheory/sets-functions-relations/set-partition.md)
into $b\ge2$ nonempty blocks, ordered by their least elements.
Choose indices $i_1<\cdots<i_k$ with $2\le k\le b$.
Let $\pi_S$ be the partition obtained by replacing the blocks
$S=\{B_{i_1},\ldots,B_{i_k}\}$ by their union, leaving the other
blocks unchanged and ordering the resulting blocks by their least
elements. Fix a [recursive tree](recursive-tree-on-a-partition.md)
$t'$ on $\pi_S$.

Put $L_1=\{B_{i_2},\ldots,B_{i_k}\}$ and
$L_2=\{B_1,\ldots,B_b\}\setminus L_1$, with the inherited block order.
Let $t_2$ be obtained from $t'$ by replacing the merged block label by
$B_{i_1}$. For each recursive tree $t_1$ on $L_1$, rooted at
$B_{i_2}$, join $t_1$ to $t_2$ by the edge $e$ from $B_{i_1}$ to
$B_{i_2}$. The number of distinct pairs $(t,e)$, where $t$ is the
recursive tree on $\pi$ constructed in this way and $e$ is its
distinguished joining edge, is exactly

$$
(k-2)!.
$$

The cases $k=2$ and $k=b$ are included.

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md)
- [Recursive trees on partition blocks](recursive-tree-on-a-partition.md)

## Proof depends on

- [Number of recursive trees on partition blocks](number-of-recursive-trees-on-a-partition.md)

## Sources

- N. Berestycki, *Recent progress in coalescent theory*, *Ensaios Matemáticos* 16 (2009), <https://doi.org/10.21711/217504322009/em161>. Section 6.1.1, proof of Lemma 6.1, the recursive tree $t_1$ on $M_1$ rooted at $\ell_{i_2}$ and equation (156); numbering as in <https://arxiv.org/abs/0909.3985>.
- C. Goldschmidt and J. B. Martin, *Random recursive trees and the Bolthausen–Sznitman coalescent*, Electron. J. Probab. 10 (2005), 718–745, <https://doi.org/10.1214/EJP.v10-265>, proof of Proposition 2.1: the $(k-2)!$ recursive trees on $\{l_{i_2},\ldots,l_{i_k}\}$ rooted at $l_{i_2}$, each joined to a recursive tree on the other labels by the edge between $l_{i_1}$ and $l_{i_2}$, give distinct recursive trees with a marked edge.
