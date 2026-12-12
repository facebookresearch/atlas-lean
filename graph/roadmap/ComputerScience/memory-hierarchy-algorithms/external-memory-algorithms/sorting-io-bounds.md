# I/O complexity of sorting indivisible records on one disk

Let
`S = sortingScale C = (N / B) · log(1 + N / B) / log(1 + M / B)`, where `N = C.records`,
`M = C.memory` and `B = C.block`. There are `lo, hi > 0` and `N₀` such that, for every
configuration with `N ≥ N₀` and `M ≥ 2`: (1) some comparison policy sorts every permutation of
`N` distinct ranks at worst-case cost at most `hi · S`; (2) every comparison policy that sorts
every permutation has average cost at least `lo · S`; (3) every policy that observes ranks and
sorts every permutation has average cost at least `lo · min(N, S)`. Costs count completed block
transfers, not internal steps; the comparison policy of (1) needs two record slots to compare
distinct records. Source: Aggarwal and Vitter, *The Input/Output Complexity
of Sorting and Related Problems*, Theorem 3.1 with `P = 1` and the permuting lower bound (3.4).
The bound with absolute ranks suffices for the full lower rate whenever the scale is `O(N)`;
when `B log(1+M/B) = o(log(1+N/B))`, comparison sorting can require asymptotically more than
routing the records with their ranks known.
