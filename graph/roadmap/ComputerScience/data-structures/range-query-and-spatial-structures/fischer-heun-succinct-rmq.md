# Fischer–Heun: range minimum queries in $2n + o(n)$ bits

Fischer and Heun gave a structure of $2n + o(n)$ bits, built in linear time, that answers range minimum queries on a static array in constant time without accessing the array; $2n - O(\log n)$ bits are necessary once the values can be distinct.

**Theorem (Fischer–Heun, 2011).** Let $n \ge 1$ and let $A[1..n]$ be an array over a totally ordered set; for $1 \le i \le j \le n$ let $\mathrm{RMQ}_A(i, j)$ be the position of a minimum of $A[i..j]$, the leftmost one in case of ties. Work on a word RAM with $\Theta(\log n)$-bit words, in which reading an entry of $A$ and comparing two entries cost $O(1)$.

- *Upper bound.* There is a data structure whose size is $2n + o(n)$ bits, not counting the array $A$, that answers every query $\mathrm{RMQ}_A(i, j)$ in $O(1)$ time without accessing $A$, and that can be constructed from $A$ in $O(n)$ time. The working space used during construction is a separate quantity, bounded in the source ("almost in-place"); the $2n + o(n)$ bits refer to the final structure.
- *Lower bound.* Suppose the ordered set has at least $n$ elements. Any scheme that stores, for each array $A[1..n]$, an encoding (all of the same length, or forming a prefix-free code) from which all values $\mathrm{RMQ}_A(i, j)$ are determined without access to $A$ must use at least $\log_2 C_n = 2n - O(\log n)$ bits for some array, where $C_n = \frac{1}{n+1}\binom{2n}{n}$: on arrays of distinct values the answers determine the Cartesian tree of $A$, and each of the $C_n$ binary trees with $n$ nodes is the Cartesian tree of some permutation of $n$ distinct values. (If the ordered set has a single element, every answer is the left endpoint $i$ and no bits are needed.)

## Expansion

The answers to all range minimum queries are determined by the Cartesian tree of $A$, which Fischer and Heun encode by a balanced-parentheses-type sequence (the 2d-Min-Heap) of $2n + O(1)$ bits in which range minima correspond to positions of minimum excess. Constant-time queries use a three-level decomposition into blocks and superblocks with sparse tables on block minima and precomputed tables for blocks of size $\frac{1}{4}\log n$, all fitting in $o(n)$ extra bits. The lower bound is the logarithm of the Catalan number.

Key unstated prerequisites needed before this node is ready for formalization:

- Cartesian trees and the equivalence between range minima and lowest common ancestors.
- Succinct rank and select and constant-time excess-minimum queries on bit vectors.
- Sparse tables and table lookup for small blocks (the Four Russians technique).

## Depends on

- [Cartesian trees are heap-ordered](../binary-search-trees-and-balanced-trees/cartesian-tree/heap-ordered-build.md)

## Proof depends on

- [Sparse-table preprocessing and range-minimum query cost](advanced-data-structures/sparse-table-preprocessing-and-query-cost.md)
- [Succinct rank and select](advanced-data-structures/succinct-rank-and-select.md)
- [Cartesian trees are heap-ordered](../binary-search-trees-and-balanced-trees/cartesian-tree/heap-ordered-build.md)
- [Constant-time lowest common ancestor queries after linear preprocessing](advanced-data-structures/linear-preprocessing-lowest-common-ancestor.md)

## Sources

- J. Fischer and V. Heun, “Space-Efficient Preprocessing Schemes for Range Minimum Queries on Static Arrays”, *SIAM Journal on Computing* 40(2) (2011), 465–492, [doi:10.1137/090779759](https://doi.org/10.1137/090779759) (main theorem; the abstract states $2n + o(n)$ bits, $O(1)$ query time and linear-time, almost in-place construction in the setting where the array is not available at query time).
