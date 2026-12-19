# Joint law of the merger and surviving tree after a uniform edge lift

**Lemma (Berestycki, §6.1.1, Lemma 6.1, equation (156)).** Let $n\ge 2$ be an integer and let $\pi=(B_1,\ldots,B_b)$ be a partition of $[n]=\{1,\ldots,n\}$ into $b\ge 2$ nonempty blocks, ordered by least element. Choose a uniform recursive tree $T$ on these blocks and then choose an edge uniformly conditional on $T$. Delete the subtree rooted at the child endpoint of the chosen edge and merge its block labels into the parent block, keeping the edges between surviving vertices. Let $\pi'$ and $T'$ be the resulting partition and tree. For a set $S$ of $k$ blocks of $\pi$, with $2\le k\le b$, let $\pi_S$ be the partition obtained by merging exactly the blocks of $S$. For every recursive tree $t'$ on $\pi_S$,

$$
\mathbb P(\pi'=\pi_S,\ T'=t')=\frac{(k-2)!}{(b-1)!(b-1)}.
$$

## Proof

There are $(b-1)!$ recursive trees on $\pi$, so uniformity gives $\mathbb P(T=t)=1/(b-1)!$ for each such tree $t$. Each tree has $b-1$ edges, so the conditional edge choice gives every pair of a tree and a marked edge probability $1/((b-1)!(b-1))$.

The reconstruction count gives exactly $(k-2)!$ pairs that lift to the specified $(\pi_S,t')$. The receiving parent is the least block of $S$ in the block order, and the deleted subtree is a recursive tree on the other $k-1$ blocks of $S$. Once that subtree is chosen, relabel the merged block of the fixed tree $t'$ by the least block of $S$ and attach the subtree's root as a child of that vertex. This uniquely determines the pre-lift tree and the marked edge, which is the attachment edge. Multiplying the number of pairs by their common probability gives the formula.

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md)
- [Recursive trees on partition blocks](recursive-tree-on-a-partition.md)

## Proof depends on

- [Number of recursive trees on partition blocks](number-of-recursive-trees-on-a-partition.md)
- [Counting recursive-tree reconstruction pairs](recursive-tree-reconstruction-count.md)

## Sources

- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos (2009), <https://doi.org/10.21711/217504322009/em161>, §6.1.1, Definition 6.3 (p. 159) and proof of Lemma 6.1, equation (156) (pp. 161–162).
