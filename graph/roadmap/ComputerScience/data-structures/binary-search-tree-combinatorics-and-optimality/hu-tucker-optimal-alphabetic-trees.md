# Hu–Tucker: optimal alphabetic trees

Hu and Tucker gave an algorithm that, given weights on $n \ge 1$ leaves in a fixed order, constructs a binary tree with the leaves in that order minimizing the weighted external path length, i.e. an optimal alphabetic prefix code, using $4n^2 + 2n$ operations.

**Theorem (Hu–Tucker, 1971).** Let $n \ge 1$ and let $w_1, \dots, w_n \ge 0$ be weights of leaves $1, \dots, n$ in this left-to-right order. A full binary tree (every internal node has two children) with $n$ leaves is *alphabetic* if its leaves, read from left to right, are $1, \dots, n$ in order; its cost is $\sum_{i=1}^{n} w_i d_i$, where $d_i$ is the depth of leaf $i$ (number of edges from the root). For $n = 1$ the only tree is the single leaf, of cost $0$. For $n \ge 2$ the Hu–Tucker algorithm runs in three phases:

- *Combination.* Maintain a sequence of nodes, initially the leaves in order, each with a weight. A node of the sequence is *square* if it is an original leaf not yet combined, and *circular* if it was created by a combination. Two nodes of the sequence are *compatible* if no square node lies strictly between them. Repeatedly choose the compatible pair of minimum total weight (ties broken in favour of the pair whose left node is leftmost, and then whose right node is leftmost), replace its left node by a new circular node whose weight is the sum and whose children are the two nodes, and delete the right node, until one node remains.
- *Level assignment.* Let $\ell_i$ be the depth of leaf $i$ in the (generally non-alphabetic) tree produced by the combination phase.
- *Reconstruction.* Build the alphabetic tree in which each leaf $i$ has depth $\ell_i$.

Then the depths $\ell_1, \dots, \ell_n$ are realized by a unique alphabetic tree, and this tree minimizes $\sum_i w_i d_i$ among all alphabetic trees with $n$ leaves. The algorithm uses $4n^2 + 2n$ operations and $4n$ storage locations.

## Expansion

The combination phase resembles Huffman's algorithm, restricted by compatibility: a circular node never blocks a combination, while a square node does, because combining across it would put it outside the subtree spanned by its neighbours. The heart of the proof is that the level sequence $(\ell_i)$ produced by the combination phase is *feasible*, that is, realized by an alphabetic tree, and that no alphabetic tree has smaller cost. These are two separate lemmas: one on the depths (the $\ell_i$ are the leaf depths of an alphabetic tree) and one on the cost (the tree of the combination phase costs at most as much as any alphabetic tree). They cannot be replaced by the claim that, at each step, some optimal alphabetic tree for the current sequence makes the minimum compatible pair siblings: the weights $3, 2, 2, 3$ first give a square node $3$, a circular node $4$ and a square node $3$, whose minimum compatible pair is the two square nodes, and these cannot be siblings while the circular node stays between them. The reconstruction phase realizes the level sequence by a left-to-right stack procedure that repeatedly combines the leftmost two adjacent nodes of maximal level.

Key unstated prerequisites needed before this node is ready for formalization:

- Full binary trees, weighted external path length and alphabetic (order-preserving) prefix codes.
- Compatibility of nodes in the work sequence (square versus circular nodes) and the tie-breaking rule of the combination phase.
- Feasibility of the combination-phase level sequence and the exchange argument for optimality.
- Reconstruction of an alphabetic tree from a feasible level sequence.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. C. Hu and A. C. Tucker, “Optimal Computer Search Trees and Variable-Length Alphabetical Codes”, *SIAM Journal on Applied Mathematics* 21(4) (1971), 514–532, [doi:10.1137/0121057](https://doi.org/10.1137/0121057) (main theorem; the abstract states the operation count $4n^2 + 2n$ and storage $4n$).
