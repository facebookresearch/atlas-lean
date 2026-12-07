# Sparse-table preprocessing and range-minimum query cost

Let a nonempty array have $m$ entries in a total order, with constant-time access to an entry and constant-time comparisons between entries. Assume each entry occupies a constant number of words on a word RAM, with words large enough for the indices and addresses used. A sparse table can be built in $O(m\log(m+1))$ time and space and can return a minimizing index of any nonempty half-open interval $[a,b)$ in $O(1)$ time. Among ties, it can return the least index.

## Depends on

- [Sparse table](../sparse-table/sparse-table.md)
- [The word-RAM model](../../../../TheoryOfComputation/parameterized-and-fine-grained-complexity/fine-grained-and-exponential-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [Entries of a built sparse table are interval minima](../sparse-table/entry-build-eq-min.md)
- [Correctness of sparse table queries](../sparse-table/query-build.md)

## Proof sketch

Replace each array entry by the pair of its value and index, ordered lexicographically. For each $k$ from $0$ to $\lfloor\log_2 m\rfloor$, store the minimum pair in every consecutive block of length $2^k$. There are $m-2^k+1$ entries at that level. The level-zero entries are the input pairs; each higher entry is the minimum of the two corresponding entries at the previous level. Building the levels takes $O(m\log(m+1))$ word operations and cells.

Precompute $g_1=0$ and $g_t=1+g_{\lfloor t/2\rfloor}$ for $2\le t\le m$. This gives $g_t=\lfloor\log_2 t\rfloor$ in $O(m)$ time and space using a shift for division by two. For a query of length $t=b-a>0$, let $k=g_t$. Since $2^k\le t<2^{k+1}$, the two length-$2^k$ blocks anchored at the interval's ends lie inside the interval and cover it. They may coincide. Two sparse-table reads and one comparison give the minimum pair and hence the desired index. The query uses only a constant number of word operations and array accesses.

## Sources

- M. A. Bender and M. Farach-Colton, [The LCA Problem Revisited](https://www3.cs.stonybrook.edu/~bender/newpub/BenderFa00-lca.pdf), *LATIN 2000*, §3, “A Faster RMQ Algorithm”. The length-indexed table replaces a most-significant-bit calculation at query time.
