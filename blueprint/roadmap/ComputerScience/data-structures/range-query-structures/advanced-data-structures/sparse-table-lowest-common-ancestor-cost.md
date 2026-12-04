# Sparse tables give constant-time lowest common ancestor queries

Let $T$ be a rooted ordered tree with $n\ge 1$ vertices numbered $0,\ldots,n-1$, supplied by child lists with constant-time access to each vertex's list and to each successive child. On a word RAM whose words can hold vertex indices, depths and all addresses used, the Euler-tour reduction with a sparse table preprocesses $T$ in $O(n\log(n+1))$ time and answers each lowest common ancestor query in $O(1)$ time. This bound counts word operations and array accesses, not the runtime of the Lean sparse-table implementation.

## Depends on

- [Rooted ordered tree](../../disjoint-sets-and-dynamic-trees/euler-tour-tree/tree.md)
- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)
- [Sparse table](../sparse-table/sparse-table.md)

## Proof depends on

- [Lowest common ancestors from Euler-tour depth minima](lowest-common-ancestors-from-euler-tour-depth-minima.md)
- [Length of the depth-annotated tour](../../disjoint-sets-and-dynamic-trees/depth-annotated-euler-tours/depth-tour-length-add-one.md)
- [Entries of a built sparse table are interval minima](../sparse-table/entry-build-eq-min.md)
- [Correctness of sparse table queries](../sparse-table/query-build.md)

## Proof sketch

Make the Euler-tour array $E$ of length $m=2n-1$, record the depths $D_i$, and store each numbered vertex's first occurrence. The depth-first walk and these writes take $O(n)$ time: every edge is traversed twice and every visit is processed in constant time. Build the sparse table on the pairs $(D_i,i)$ ordered lexicographically, so a minimum returns a depth and a minimizing index. Each pair takes a constant number of words, and comparisons take constant time.

For each $k$ from $0$ to $\lfloor\log_2 m\rfloor$, store the minimum of each block of length $2^k$. There are $m-2^k+1$ entries at that level. Level zero holds the input pairs, and each higher entry is the minimum of the two corresponding half blocks. Thus all levels take $O(m\log(m+1))$ word operations and cells. In addition, fill a table $g_1=0$, $g_t=1+g_{\lfloor t/2\rfloor}$ for $2\le t\le m$. This gives $g_t=\lfloor\log_2 t\rfloor$ in $O(m)$ preprocessing, without assuming a unit-time logarithm instruction.

For a query, sort the two first occurrence indices as $a\le b$ and query the half-open interval $[a,b+1)$. Its length $t=b-a+1$ is positive. For $k=g_t$, the two length-$2^k$ blocks anchored at its left and right ends cover the interval because $2^k\le t<2^{k+1}$. They may coincide. Two sparse-table reads and one comparison yield a minimizing pair $(D_i,i)$. Returning $E_i$ gives the required ancestor. All operations in this query use a constant number of word operations and array accesses.

## Sources

- M. A. Bender and M. Farach-Colton, [The LCA Problem Revisited](https://www3.cs.stonybrook.edu/~bender/newpub/BenderFa00-lca.pdf), *LATIN 2000*, §2, Lemma 3 and §3, “A Faster RMQ Algorithm”. The length-indexed table replaces the most-significant-bit computation discussed in §3.
