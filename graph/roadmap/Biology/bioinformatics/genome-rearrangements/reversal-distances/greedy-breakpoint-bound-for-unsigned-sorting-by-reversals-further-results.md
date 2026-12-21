# Greedy breakpoint algorithm for sorting by reversals: further results

Kececioglu and Sankoff (1995) prove, besides the [breakpoint bound for the greedy algorithm](greedy-sorting-by-reversals/greedy-run-length-le-and-sorts.md) and the result that [greedy sorting uses at most twice the reversal distance](greedy-sorting-by-reversals/greedy-run-length-le-two-mul-udist.md) (their Corollary 1): (1) the greedy algorithm can be implemented in $O(n^2)$ time and $O(n)$ space, by finding the greedy reversal of each of the $O(n)$ iterations in $O(n)$ time (their Section 2.2); and (2) an exact branch-and-bound algorithm, with a lower bound from maximum-weight matchings and linear programming, running in $O(mL(n, n))$ time and $O(n^2)$ space, where $m$ is the size of the search tree and $L(n, n)$ the time to solve a linear program with $n$ variables and $n$ constraints (their Section 3).

## Remarks

**The source's version.** Kececioglu and Sankoff state, as their Corollary 1 (Section 2, p. 188): "The greedy algorithm is a 2-approximation algorithm for sorting by reversals." Its page is [Greedy sorting uses at most twice the reversal distance](greedy-sorting-by-reversals/greedy-run-length-le-two-mul-udist.md).

## Depends on

- [Greedy breakpoint algorithm for sorting by reversals](greedy-sorting-by-reversals/greedy-run-length-le-and-sorts.md)
- [Unsigned reversal distance of a permutation of 1, …, n](../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/udist.md)

## Proof depends on

- [Unsigned breakpoints are at most twice the unsigned reversal distance](../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/ub-le-two-mul-udist.md)

## Expansion

1. The $O(n)$-time search for a greedy reversal and the resulting $O(n^2)$ bound.
2. The matching lower bound of Section 3.1 and its relation with $\Phi(\pi)/2$.
3. The branch-and-bound algorithm of Fig. 7 and its correctness and complexity.

## Sources

- J. Kececioglu and D. Sankoff, Exact and approximation algorithms for sorting by reversals, with application to genome rearrangement, Algorithmica 13 (1995), 180–210. <https://doi.org/10.1007/BF01188586>
