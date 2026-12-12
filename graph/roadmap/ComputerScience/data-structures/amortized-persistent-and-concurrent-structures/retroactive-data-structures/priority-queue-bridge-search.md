# Augmented search trees find bridge cuts and key extrema

For an admissible [priority-queue history](retroactive-priority-queue-history.md) with $m$ updates, an augmented comparison search tree ordered by the update times supports the following reads in $O(\log(m+2))$ time:

- the last bridge at or before a specified cut and the first bridge at or after it;
- the maximum absent key whose insertion lies after a specified cut, and the minimum present key whose insertion lies at or before a specified cut (or an absent answer for an empty set).

Here “present” means membership in the current $Q_{\mathrm{now}}$. The tree supports insertion or removal of an update record and a membership-flag change at a specified insertion record in logarithmic time. These operations maintain the summaries; the caller supplies the correct post-edit membership flags.

## Proof sketch

Use the [weights whose prefix sums are zero at bridges](priority-queue-bridges-are-zero-prefixes.md). For each nonempty contiguous block $X$, cache its weight sum $s(X)$, the minimum $p(X)$ of its **nonempty** relative prefix sums, the maximum nonpresent insertion key, and the minimum present insertion key. The extrema are optional and carry the insertion time with the key. Concatenating two adjacent blocks $X,Y$ combines sums by addition and minima by

$$p(XY)=\min(p(X),s(X)+p(Y)).$$

The key extrema combine by maximum and minimum over the available values. Thus a node can be recomputed from its children and its own record in constant time. An empty block contributes no prefix candidate and no key extrema. Rotations change only a constant number of local summaries. For example, the [AVL height bound](../../binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/height-le-log2.md) and the [insertion](../../binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/time-insert-t-le-log2.md) and [deletion](../../binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/time-delete-t-le-log2.md) bounds give a logarithmic-height implementation; adding these summaries changes the work per affected node by only a constant.

The subtrees and individual records wholly contained in a consecutive range can be grouped into $O(\log(m+2))$ consecutive blocks: only the two boundary search paths need to be split. To find a bridge in the range of nonempty prefixes ending at records in those blocks, compute the absolute weight prefix at the range's left boundary, and walk the blocks in time order to determine the prefix $c$ entering each block. The minimum absolute prefix ending within $X$ is $c+p(X)$. Since every absolute prefix is nonnegative, $X$ contains a zero exactly when $c+p(X)=0$. Among the blocks with a zero, take the leftmost or rightmost as requested, then descend that block with the same test to locate the first or last zero there. Cut $0$ is considered separately and is always a bridge. An extremum over a time prefix or suffix is obtained by combining its blocks' key summaries; the stored insertion time makes a subsequent flag change addressable.

## Depends on

- [Histories and bridges for a partially retroactive priority queue](retroactive-priority-queue-history.md)

## Proof depends on

- [Bridges are zero prefixes of the signed priority-queue history](priority-queue-bridges-are-zero-prefixes.md)
- [The AVL height bound](../../binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/height-le-log2.md)
- [The AVL insertion bound](../../binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/time-insert-t-le-log2.md)
- [The AVL deletion bound](../../binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/time-delete-t-le-log2.md)

## Sources

- [Demaine, Iacono and Langerman, *Retroactive data structures*](https://doi.org/10.1145/1240233.1240236), Section 5.4, proof of Theorem 9. This is an ordered-tree implementation of the signed-prefix and time-restricted-extremum queries with explicit summaries.
