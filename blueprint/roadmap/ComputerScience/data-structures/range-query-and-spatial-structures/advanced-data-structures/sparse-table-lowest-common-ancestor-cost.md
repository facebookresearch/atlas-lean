# Sparse tables give constant-time lowest common ancestor queries

Let $T$ be a rooted ordered tree with $n\ge 1$ vertices numbered $0,\ldots,n-1$, supplied by child lists with constant-time access to each vertex's list and to each successive child. On a word RAM whose words can hold vertex indices, depths and all addresses used, the Euler-tour reduction with a sparse table preprocesses $T$ in $O(n\log(n+1))$ time and answers each lowest common ancestor query in $O(1)$ time. This bound counts word operations and array accesses.

## Depends on

- [Rooted ordered tree](../../disjoint-sets-and-dynamic-trees/euler-tour-tree/tree.md)
- [Depth-annotated Euler tour](../../disjoint-sets-and-dynamic-trees/depth-annotated-euler-tours/depth-tour.md)
- [The word-RAM model](../../../../TheoryOfComputation/parameterized-and-fine-grained-complexity/fine-grained-and-exponential-complexity/fine-grained-hypotheses/the-word-ram-model.md)
- [Sparse table](../sparse-table/sparse-table.md)

## Proof depends on

- [Lowest common ancestors from Euler-tour depth minima](lowest-common-ancestors-from-euler-tour-depth-minima.md)
- [Length of the depth-annotated tour](../../disjoint-sets-and-dynamic-trees/depth-annotated-euler-tours/depth-tour-length-add-one.md)
- [Sparse-table preprocessing and range-minimum query cost](sparse-table-preprocessing-and-query-cost.md)

## Proof sketch

Store the Euler-tour array $E$ of length $m=2n-1$, its depths, and the first occurrence of every numbered vertex. The depth-first walk and these writes take $O(n)$ time: every edge is traversed twice and every visit is processed in constant time. Build the sparse table on the depth array, with a minimizing index as its answer. This takes $O(m\log(m+1))$ time; the entries are depths, each stored in one word.

For a query, sort the first occurrence indices as $a\le b$ and ask for a minimizing index $i$ in the half-open interval $[a,b+1)$. Its length is positive. Return $E_i$. The Euler-tour minimum identifies the required ancestor, and the sparse-table query and the conversion of its answer both take constant time.

## Sources

- M. A. Bender and M. Farach-Colton, [The LCA Problem Revisited](https://www3.cs.stonybrook.edu/~bender/newpub/BenderFa00-lca.pdf), *LATIN 2000*, §2, Lemma 3 and §3, “A Faster RMQ Algorithm”.
