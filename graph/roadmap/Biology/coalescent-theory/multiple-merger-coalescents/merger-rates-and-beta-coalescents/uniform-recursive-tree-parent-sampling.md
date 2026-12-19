# Independent uniform parent choices generate a uniform recursive tree

**Lemma (Berestycki, §6.1.1, paragraph after Definition 6.2 and Definition 6.3).** Let $n\ge 1$ be an integer and let $\pi=(B_1,\ldots,B_b)$ be a partition of $[n]=\{1,\ldots,n\}$ into $b\ge 1$ nonempty blocks, ordered by least element. For each $2\le j\le b$, choose the parent of $B_j$ uniformly from $B_1,\ldots,B_{j-1}$, independently of the other choices. The resulting tree, rooted at $B_1$, is uniform among recursive trees on $\pi$.

## Proof

Every list of allowed parent choices gives a recursive tree. Starting with $B_1$, add the blocks in order; each new block is attached by one edge to a block already present. This keeps the graph a tree and makes each child's index larger than its parent's. Conversely, every recursive tree on $\pi$ determines one such list by recording the parent of each nonroot block, and attaching the blocks according to that list recovers all its edges. Thus the lists and the recursive trees are in bijection.

By independence, any particular list has probability $\prod_{j=2}^{b}1/(j-1)=1/(b-1)!$. Since each tree comes from exactly one list, all trees have the same probability. For $b=1$ the list is empty and the single-vertex tree occurs with probability one.

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../../SetTheory/sets-functions-relations/set-partition.md)
- [Recursive trees on partition blocks](recursive-tree-on-a-partition.md)

## Sources

- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos (2009), <https://doi.org/10.21711/217504322009/em161>, §6.1.1, paragraph after Definition 6.2 and Definition 6.3 (p. 159).
