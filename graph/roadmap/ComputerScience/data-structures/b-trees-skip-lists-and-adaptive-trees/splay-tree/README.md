# Splay tree

A splay tree is a binary search tree that, after every access, moves the accessed node to the
root by splaying. Its amortized analysis uses a sum-of-logs potential built from arbitrary
positive item weights: the access lemma bounds the amortized cost of a splay by
$3 \log_2 (W / s(x)) + 1$, and the potential method turns it into bounds on access sequences,
the balance theorem (unit weights) and static optimality (weights equal to the access
frequencies) (Sleator and Tarjan, *Self-adjusting binary search trees*, J. ACM 32(3) (1985)).

- [Root key of a splay tree](root.md)
- [Splay operation](splay.md)
- [Splaying the empty tree](splay-nil.md)
- [Splaying preserves the inorder traversal](inorder-splay.md)
- [Splaying preserves membership](mem-splay.md)
- [Splaying preserves the number of nodes](num-nodes-splay.md)
- [Splaying preserves the search-tree property](ordered-splay.md)
- [Splaying a present key brings it to the root](root-splay-of-mem.md)
- [Root key after splaying a present key](root-splay-of-mem-2.md)
- [Search-path split at a key](split.md)
- [Splay-tree split parts contain only original keys](mem-of-mem-split.md)
- [Keys other than the split key survive a split](mem-split-of-mem.md)
- [Splitting an ordered tree separates the keys around the split key](all-split.md)
- [Both parts of a split search tree are search trees](ordered-split.md)
- [Splay-tree insertion](insert.md)
- [Splay-tree access](access.md)
- [Splay-tree membership test](contains.md)
- [The tree returned by a splay-tree access](access-snd.md)
- [Keys after splay-tree insertion](mem-insert.md)
- [Splay-tree insertion preserves the search-tree property](ordered-insert.md)
- [Splay-tree insertion puts the inserted key at the root](root-insert.md)
- [Correctness of the splay-tree membership test](contains-eq-true-iff.md)
- [Splay-tree potential](potential.md)
- [Number of rotations performed by splaying](rotations.md)
- [Cost of a splay](cost.md)
- [Subtree at the end of the search path](focus.md)
- [Access lemma for splay trees (unit weights)](access-lemma.md)
- [Amortized cost of a splay is at most $3 \log_2 n + 1$](amortized-cost-le.md)
- [The splay-tree potential is nonnegative](potential-nonneg.md)
- [Upper bound on the splay-tree potential](potential-le.md)
- [Trees of a run of splays](splay-run.md)
- [Splaying preserves the number of nodes along a run](num-nodes-splay-run.md)
- [Balance theorem for splay trees](balance-theorem.md)
- [Weight of a binary tree](weight.md)
- [Weighted splay-tree potential](potential-w.md)
- [Unit weights give the number of nodes](weight-one.md)
- [Unit-weight potential is the splay-tree potential](potential-eq-potential-w-one.md)
- [Splaying preserves the weight of a tree](weight-splay.md)
- [Access lemma for splay trees](access-lemma-weighted.md)
- [In a search tree the search for a present key ends at its node](focus-eq-node-of-mem.md)
- [Amortized cost of accessing a present key](amortized-cost-le-weighted.md)
- [Splay-tree access bound for arbitrary weights](access-sequence-le-weighted.md)
- [Access frequency](access-count.md)
- [Static optimality of splay trees](static-optimality.md)

## Related topics

- [Amortized analysis](../../amortized-persistent-and-concurrent-structures/amortized-analysis/README.md): the potential method used for the
  balance theorem and static optimality.
- [Binary search tree](../../binary-search-trees-and-balanced-trees/binary-search-tree/README.md): the underlying tree, inorder traversal
  and search-tree invariant.
- [Link-cut tree](../../disjoint-sets-and-dynamic-trees/link-cut-tree/README.md): Sleator and
  Tarjan's dynamic trees, whose amortized analysis uses splaying.

- [Amortized cost of `delete` is at most `5 log₂ n + 2`](amortized-delete-le.md)

- [Amortized cost of the book's insert is at most `4 log₂ n + 2`](amortized-nipkow-insert-le.md)

- [Amortized cost of `splayMax` is at most `3 log₂ n + 1`](amortized-splay-max-le.md)

- [Cost of `delete`](cost-delete.md)

- [Cost of the book's insert](cost-insert.md)

- [Cost of `splayMax`](cost-max.md)

- [Delete](delete.md)

- [Delete eq of eq nil](delete-eq-of-eq-nil.md)

- [Delete eq of eq node](delete-eq-of-eq-node.md)

- [Delete eq of ne](delete-eq-of-ne.md)

- [The maximum key splays to the root](exists-max-splay.md)

- [Inorder delete](inorder-delete.md)

- [Inorder nipkow Insert of mem](inorder-nipkow-insert-of-mem.md)

- [Inorder nipkow Insert of not mem](inorder-nipkow-insert-of-not-mem.md)

- [Inorder splay Max](inorder-splay-max.md)

- [Splay-tree insertion and the book's insertion agree](insert-eq-nipkow-insert.md)

- [Mem delete](mem-delete.md)

- [Mem nipkow Insert](mem-nipkow-insert.md)

- [Mem splay Max](mem-splay-max.md)

- [Nipkow Insert](nipkow-insert.md)

- [Nipkow Insert eq of eq](nipkow-insert-eq-of-eq.md)

- [Nipkow Insert eq of gt](nipkow-insert-eq-of-gt.md)

- [Nipkow Insert eq of lt](nipkow-insert-eq-of-lt.md)

- [Nipkow Insert eq of nil](nipkow-insert-eq-of-nil.md)

- [Num Nodes delete of mem](num-nodes-delete-of-mem.md)

- [Num Nodes delete of not mem](num-nodes-delete-of-not-mem.md)

- [Num Nodes nipkow Insert of mem](num-nodes-nipkow-insert-of-mem.md)

- [Num Nodes nipkow Insert of not mem](num-nodes-nipkow-insert-of-not-mem.md)

- [Num Nodes splay Max](num-nodes-splay-max.md)

- [Ordered delete](ordered-delete.md)

- [Ordered nipkow Insert](ordered-nipkow-insert.md)

- [Ordered splay Max](ordered-splay-max.md)

- [Number of rotations performed by `splayMax`](rotations-max.md)

- [Splaying for the rightmost key costs as many rotations as splaying for an upper bound](rotations-max-eq-rotations.md)

- [Splay Max](splay-max.md)

- [Splay Max eq nil](splay-max-eq-nil.md)

- [Characterisation of `splayMax`](splay-max-eq-node.md)

- [Splay Max ne nil](splay-max-ne-nil.md)

- [Splay Max nil](splay-max-nil.md)

- [Splay bounds](splay-bounds.md)

- [Splay eq nil](splay-eq-nil.md)

- [Splaying the maximum equals splaying a key above all keys](splay-max-eq-splay.md)
