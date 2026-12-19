# Probability of merging a fixed set of blocks by a uniform edge lift

**Lemma (Berestycki, §6.1.1, equation (157)).** Let $n\ge 2$ be an integer and let $\pi=(B_1,\ldots,B_b)$ be a partition of $[n]=\{1,\ldots,n\}$ into $b\ge 2$ nonempty blocks, ordered by least element. Choose a uniform recursive tree on $\pi$ and choose an edge uniformly conditional on the tree. Let $\pi'$ be the partition obtained by lifting that edge: delete the subtree at its child endpoint and merge all the blocks labeling that subtree into the parent block, retaining the edges between surviving vertices. For a fixed set $S$ of $k$ blocks of $\pi$, with $2\le k\le b$, let $\pi_S$ be obtained by merging exactly the blocks of $S$. Then

$$
\mathbb P(\pi'=\pi_S)=\frac{(k-2)!(b-k)!}{(b-1)!(b-1)}.
$$

## Proof

Let $T'$ be the tree after lifting. Removing the child subtree leaves a rooted tree, and every deleted block has a larger least element than the receiving parent block, so the merged block keeps the parent's least element and the surviving edges preserve the block order; hence $T'$ is recursive on $\pi'$.

The partition $\pi_S$ has $b-k+1$ blocks, so there are $(b-k)!$ recursive trees on it. The event $\{\pi'=\pi_S\}$ is the disjoint union of $\{\pi'=\pi_S,\ T'=t'\}$ over those recursive trees $t'$. By the joint-law lemma, each such event has probability $(k-2)!/((b-1)!(b-1))$. Summing over the output trees gives the formula.

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md)
- [Recursive trees on partition blocks](recursive-tree-on-a-partition.md)

## Proof depends on

- [Number of recursive trees on partition blocks](number-of-recursive-trees-on-a-partition.md)
- [Joint law of the merger and surviving tree after a uniform edge lift](edge-lift-joint-law.md)

## Sources

- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos (2009), <https://doi.org/10.21711/217504322009/em161>, §6.1.1, edge-lifting construction and Definition 6.3 (p. 159), and equation (157) and the parenthetical derivation immediately following it (p. 162).
