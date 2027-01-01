# Bent–Sleator–Tarjan: biased search trees

Bent, Sleator and Tarjan designed biased search trees, in which an item of weight $w$ out of total weight $W$ lies at depth $O(1 + \log(W/w))$, and insertions, deletions, joins, splits and weight changes take amortized time logarithmic in a ratio of total weight to item weight.

**Theorem (Bent–Sleator–Tarjan, 1985).** Consider search trees storing items from a totally ordered set, each item $i$ carrying a positive weight $w_i$ supplied by the user; a tree's total weight is $W = \sum_i w_i$, and operations act by comparisons and pointer changes, with $\lfloor \log_2 w \rfloor$ of a weight computable in $O(1)$ time. The source's biased $2,b$ trees (and its biased binary trees) satisfy:

- an item $i$ of a tree of total weight $W$ lies at depth $O(1 + \log(W/w_i))$, so it is accessed in $O(1 + \log(W/w_i))$ worst-case time;
- every update operation, namely inserting an item, deleting an item, joining two nonempty trees $T_1, T_2$ all of whose items in $T_1$ precede those in $T_2$, splitting a tree at an item, and changing the weight of an item from $w_i$ to $w_i'$, takes amortized time $O(1 + \log(W^{\ast}/w^{\ast}))$, where $W^{\ast}$ is the largest total weight of a tree involved before or after the operation, and $w^{\ast}$ is the smallest weight among the items the operation is about: the inserted or deleted item and its predecessor and successor in key order when present, the last item of $T_1$ and the first item of $T_2$ for a join, the splitting item for a split, and both the old and the new weight $w_i, w_i'$ for a weight change.

The additive $1$ inside $O(1 + \cdot)$ covers the case $W^{\ast} = w^{\ast}$ (for example, inserting into an empty tree still costs $\Omega(1)$).

## Expansion

Each item's node is placed at depth $O(1 + \log(W/w_i))$ by assigning it the rank $\lfloor \log_2 w_i \rfloor$ and requiring ranks to decrease along paths in a controlled way: in a biased $2,b$ tree every internal node has between $2$ and $b$ children and ranks of internal nodes exceed the ranks of their children, with a balance condition on neighbouring subtrees (globally or locally biased). Join and split walk down the right or left spine of the trees involved and redistribute nodes, and a potential function counting nodes that violate a stronger rank condition pays for the restructuring. Insertion and deletion are implemented by split and join, and a weight change by deletion and reinsertion, which is why the bounds involve the neighbours and both weights.

Key unstated prerequisites needed before this node is ready for formalization:

- Search trees with weights and the rank $\lfloor \log_2 w_i \rfloor$ of an item.
- Biased $2,b$ trees, their rank and balance conditions, and the depth bound $O(1 + \log(W/w_i))$.
- Amortized analysis of join and split by a potential function on rank violations, and the derivation of the other updates from join and split.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. W. Bent, D. D. Sleator and R. E. Tarjan, “Biased Search Trees”, *SIAM Journal on Computing* 14(3) (1985), 545–568, [doi:10.1137/0214041](https://doi.org/10.1137/0214041) (main results on access depth and amortized update times of biased $2,b$ trees; the abstract states that average access time is within a constant factor of the minimum).
