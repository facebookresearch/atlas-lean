# Colless index

The unnormalized Colless index measures imbalance in the branching pattern of one fixed [rooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md). Its input is the tree topology, not branch lengths, dates or a sample from a specified probability law.

Let $T$ have a finite nonempty set of distinctly labeled leaves, unordered children, and exactly two children at each internal vertex. Write $I(T)$ for the internal vertices and $n(u)$ for the number of descendant leaves of $u$, counting a leaf itself. If $v$ has children $v_1,v_2$, its contribution is the absolute difference of their leaf counts. The **Colless index** is the nonnegative integer

$$
C(T)=\sum_{v\in I(T)} |n(v_1)-n(v_2)|.
$$

## Examples

A one-leaf tree has no internal vertices, so its index is the empty sum, zero. For four leaves, two cherries joined at a new root have index zero. A root with a single leaf on one side and a three-leaf subtree on the other has index $2+1+0=3$.

## Related results

- [Root decomposition](colless-index-join.md) separates the root's contribution from those of the two subtrees; [the ordered-size version](colless-index-join-of-le.md) removes the absolute value.
- [Relabeling leaves](colless-index-relabel-2.md) preserves the index.
- [Zero index](colless-index-eq-zero-iff-2.md) characterizes the fully symmetric shape. The [classical comb bound](../sackin-and-colless-building-blocks/colless-like-balance-indices/combs-maximize-colless-like-indices.md) describes the opposite extreme for a fixed number of leaves.

## Sources

- T. M. Coronado, M. Fischer, L. Herbst, F. Rosselló and K. Wicke, [“On the minimum value of the Colless index and the bifurcating trees that achieve it”](https://doi.org/10.1007/s00285-020-01488-9), *Journal of Mathematical Biology* 80 (2020), 1993–2054. [Author manuscript, §2, Definition 3](https://arxiv.org/abs/1907.05064v2) defines the index on tree shapes. On a tree with named leaves, the same formula ignores the names because each summand uses only descendant-leaf counts. Lemma 1 and Corollary 1 give the separate root and zero-index results.
