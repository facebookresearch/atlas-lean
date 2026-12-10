# Minimum Degree Selection optimality Bound

Minimum-degree selection on a finite directed reaction network, for `c ≥ 1` compression
levels. `History` starts with singleton reactions, merges disjoint adjacent pairs at each
level until its matching is maximal, and carries unmatched nodes forward. `Round` chooses
a vertex of minimum positive residual arc degree and any available neighbor; arc degree
counts incoming plus outgoing edges, so a bidirected edge contributes twice.

At every actual pick within a component round, if some residual vertex has arc degree one,
the matching number before the pick equals one plus the matching number afterward. If the
selected minimum positive arc degree exceeds one, the matching number before the pick is
at most two plus the matching number afterward. `roundSteps` records these residual states;
`afterPair` isolates the selected endpoints, which does not affect the remaining matching
number.

These step claims and the component factor-of-two bound hold uniformly over all histories
of length `x.val < c` and all legal component rounds, with the round representing level
`x.val + 1`. Across the supplied history, the optimum is at most the number of merges plus
`s = h.noLeaf`, and at most the minimum of this and twice the merge count. Here `h.levelOpt`
sums maximum matching sizes on the level inputs visited by this history, as in the source's
level-by-level argument; it does not maximize total merges over alternative compression
histories. `h.noLeaf` counts steps at which no remaining vertex has arc degree one.

## Sources

- F. Ay, M. Dang and T. Kahveci, "Metabolic network alignment in large scale by network compression", BMC Bioinformatics 13, Suppl. 3 (2012), S2, Methods, "Minimum degree selection (MDS) method", Lemmas 1–2 and Theorem 1, "Optimality analysis for MDS", https://doi.org/10.1186/1471-2105-13-s3-s2, PMCID PMC3402922.
