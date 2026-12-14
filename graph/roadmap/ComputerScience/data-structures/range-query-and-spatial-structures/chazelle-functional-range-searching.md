# Chazelle: a functional approach to orthogonal range searching

Chazelle's functional approach, combining compressed range trees, rank-space reduction and filtering search, gave two-dimensional orthogonal range reporting with logarithmic query time in near-linear space and range counting in linear space.

**Theorem (Chazelle, 1988).** For $n \ge 4$ points in the plane and axis-parallel query rectangles reporting the $k$ points inside: (a) there is a pointer-machine structure with $O(n \log n / \log\log n)$ space and $O(\log n + k)$ query time; (b) for every fixed $\varepsilon > 0$ there is a RAM structure with $O(n \log^{\varepsilon} n)$ space and $O(\log n + k)$ query time; and (c) range counting (reporting only $k$) admits a RAM structure with $O(n)$ space and $O(\log n)$ query time.

## Expansion

Points are replaced by their ranks, and a range tree on the first coordinate is stored in compressed form: each node keeps, instead of its sorted point list, a bit vector (or a small-alphabet sequence) recording which child each point goes to, with rank structures to follow a point down the tree in constant time. Filtering search balances the cost of locating the canonical nodes against the output size. Increasing the fan-out of the tree to $\log^{\varepsilon} n$ trades space for query time on the RAM.

Key unstated prerequisites needed before this node is ready for formalization:

- Range trees and canonical decompositions of query ranges.
- Succinct rank and select on bit vectors and small-alphabet sequences.
- Rank-space reduction and filtering search.

## Depends on

None.

## Proof depends on

- [Range tree](range-tree/range-tree.md)
- [Succinct rank and select](advanced-data-structures/succinct-rank-and-select.md)

## Sources

- B. Chazelle, “A Functional Approach to Data Structures and Its Use in Multidimensional Searching”, *SIAM Journal on Computing* 17(3) (1988), 427–462, [doi:10.1137/0217026](https://doi.org/10.1137/0217026) (main theorems, stated in Section 1).
