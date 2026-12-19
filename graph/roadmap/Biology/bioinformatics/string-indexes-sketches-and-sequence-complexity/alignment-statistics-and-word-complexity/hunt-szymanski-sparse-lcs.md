# Hunt-Szymanski sparse LCS algorithm

The longest common subsequence of two sequences can be computed in O((r + n) log n) time, where r is the number of matching pairs of positions, which is far below quadratic when matches are sparse.

Let $a=a_1\cdots a_m$ and $b=b_1\cdots b_n$ with $m\le n$, and let $r=\#\{(i,j):a_i=b_j\}$ be the number of matching pairs. For $k\ge1$ let $T_i[k]$ be the smallest $j$ such that $a_1\cdots a_i$ and $b_1\cdots b_j$ have a common subsequence of length $k$.

**Theorem (Hunt–Szymanski, 1977).** Under the hypotheses above, processing the matches of each $a_i$ in decreasing order of $j$ and updating the strictly increasing threshold array by binary search computes the length of a longest common subsequence, and one such subsequence, in time

$$
O\big((r+n)\log n\big).
$$

Each match $(i,j)$ changes at most one threshold entry, which is found by binary search in the increasing array $T_i$; processing matches in decreasing $j$ avoids using two matches from the same $a_i$.

## Depends on

- [Longest common subsequence length is a Needleman–Wunsch instance](../../sequence-alignment/pairwise-sequence-alignment/longest-common-subsequence-length-eq-nw.md)

## Proof depends on

- [Longest common subsequence length is a Needleman–Wunsch instance](../../sequence-alignment/pairwise-sequence-alignment/longest-common-subsequence-length-eq-nw.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Match points and threshold arrays T_k (smallest end of a common subsequence of length k).
2. Monotone update of thresholds per match with binary search.
3. O((r+n) log n) running time and recovery of an LCS.

## Sources

- [J. W. Hunt and T. G. Szymanski, *A fast algorithm for computing longest common subsequences*, Communications of the ACM (1977)](https://doi.org/10.1145/359581.359603)
