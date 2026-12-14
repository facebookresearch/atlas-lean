# Ergün–Kannan–Kumar–Rubinfeld–Viswanathan: testing sortedness with $O(\log n/\varepsilon)$ queries

Ergün, Kannan, Kumar, Rubinfeld and Viswanathan showed that whether an array of $n$ elements is sorted can be tested with $O(\log n/\varepsilon)$ queries by checking the consistency of binary searches for randomly chosen entries.

**Theorem (Ergün–Kannan–Kumar–Rubinfeld–Viswanathan, 2000).** Fix $0<\varepsilon\le1$. Let $n \ge 2$ and let $A[1..n]$ be an array of distinct elements of a totally ordered set, and call $A$ $\varepsilon$-far from sorted if at least $\varepsilon n$ entries must be changed to make it sorted (non-decreasing). The tester that, $O(1/\varepsilon)$ times, picks a uniformly random index $i$, performs a binary search for the value $A[i]$ in $A$, and rejects if the search does not end at position $i$ or encounters an inconsistency, makes $O(\log n/\varepsilon)$ queries, accepts every sorted array with probability $1$, and rejects every array that is $\varepsilon$-far from sorted with probability at least $2/3$.

## Expansion

Call an index good if the binary search for $A[i]$ ends at $i$ without inconsistency. For any two good indices $i < j$, the binary search paths to $A[i]$ and $A[j]$ diverge at some node, and consistency of the comparisons along the paths forces $A[i] < A[j]$. Hence the good indices form a sorted subsequence, so if $A$ is $\varepsilon$-far from sorted, at least $\varepsilon n$ indices are bad, and $O(1/\varepsilon)$ independent random samples hit one with constant probability. Distinctness can be ensured by breaking ties by position.

Key unstated prerequisites needed before this node is ready for formalization:

- Binary search on arrays and its behaviour on unsorted inputs.
- Distance to sortedness (via the longest increasing subsequence).
- Spot-checking and one-sided property testing.

## Depends on

- [Distance](../../../property-testing-of-graphs-and-functions/distance.md)

## Proof depends on

- [Distance](../../../property-testing-of-graphs-and-functions/distance.md)
- [Binary search on a sorted array finds exactly its members](../../../../sorting-and-searching/binary-search/bin-search-eq-some-iff-mem.md)

## Sources

- F. Ergün, S. Kannan, S. Kumar, R. Rubinfeld and M. Viswanathan, “Spot-Checkers”, *Journal of Computer and System Sciences* 60(3) (2000), 717–751, [doi:10.1006/jcss.1999.1692](https://doi.org/10.1006/jcss.1999.1692) (sortedness spot-checker theorem).
