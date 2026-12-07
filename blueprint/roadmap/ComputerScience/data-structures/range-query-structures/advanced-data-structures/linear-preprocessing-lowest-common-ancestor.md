# Constant-time lowest common ancestor queries after linear preprocessing

Let $T$ be a rooted ordered tree with $n\ge1$ vertices numbered $0,\ldots,n-1$, given by child lists with constant-time access to each vertex's list and to each successive child. On a word RAM whose words can hold vertex indices, depths, and all addresses used, there is an $O(n)$-time, $O(n)$-space preprocessing algorithm that returns the lowest common ancestor of any two vertices in $O(1)$ time.

## Depends on

- [Rooted ordered tree](../../disjoint-sets-and-dynamic-trees/euler-tour-tree/tree.md)
- [The word-RAM model](../../../../TheoryOfComputation/parameterized-and-fine-grained-complexity/fine-grained-and-exponential-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [Lowest common ancestors from Euler-tour depth minima](lowest-common-ancestors-from-euler-tour-depth-minima.md)
- [The node equation for the depth-annotated tour](../../disjoint-sets-and-dynamic-trees/depth-annotated-euler-tours/depth-tour-node.md)
- [Length of the depth-annotated tour](../../disjoint-sets-and-dynamic-trees/depth-annotated-euler-tours/depth-tour-length-add-one.md)
- [Sparse-table preprocessing and range-minimum query cost](sparse-table-preprocessing-and-query-cost.md)

## Proof sketch

Record the starting root and the destination of every traversal of a tree edge, including returns. Store these $m=2n-1$ visits, their depths, and the first visit of each vertex in $O(n)$ time and space. Adjacent depths differ by $+1$ or $-1$, since each traversal steps to a child or a parent. The ancestor query reduces to finding a minimizing position of the depth array on the nonempty interval between the two first visits, inclusive.

Choose the block length $b$ to be the largest power of two not exceeding $\max(1,\lfloor\frac12\log_2 m\rfloor)$. The choice is computable during preprocessing by shifts. Split the array into blocks of length $b$, except possibly the last. Block indices and offsets can then be computed with shifts and a mask. For the final short block, pad the sequence of differences with $+1$ steps for the purpose of encoding its type; use only real positions when taking the block minimum or querying it.

Within a block, all answers depend only on its $b-1$ signs, not its initial depth. Encode the signs in a word and precompute a table for every possible type. For a fixed type and starting offset, scan increasing right endpoints and update the leftmost minimizing offset, so all intervals for that type cost $O(b^2)$ time and space. There are $2^{b-1}$ types. For large $m$, $2^{b-1}\le\sqrt m$ and $b=\Theta(\log m)$, so $O(2^{b-1}b^2)=O(m)$. The bounded small cases, including $b=1$, also take linear cost. A scan of the real depth array computes each block's type and its minimizing position in total $O(m)$ time.

Build a sparse table on the minima of the $q=\lceil m/b\rceil$ blocks, retaining the positions in the original array. Its preprocessing takes $O(q\log(q+1))=O(m)$ time and space. A query inside one block uses only its type table. A query crossing blocks compares the minimizing positions from the left suffix, the right prefix, and, if nonempty, the intervening full blocks. Two type-table lookups and at most one sparse-table query suffice, and comparisons use the depths at the returned positions. The vertex at any minimizing position is the lowest common ancestor.

## Sources

- M. A. Bender and M. Farach-Colton, [The LCA Problem Revisited](https://www3.cs.stonybrook.edu/~bender/newpub/BenderFa00-lca.pdf), *LATIN 2000*, §2, Lemma 3 and Observation 4, and §4, “An $\langle O(n), O(1)\rangle$-Time Algorithm for $\pm1$RMQ”. The block length is rounded down to a power of two to use shifts and a mask.
