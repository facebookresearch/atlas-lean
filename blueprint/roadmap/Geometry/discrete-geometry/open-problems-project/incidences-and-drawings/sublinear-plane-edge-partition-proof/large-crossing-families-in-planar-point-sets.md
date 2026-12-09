# Large crossing families in planar point sets

There are absolute constants $C>0$ and $n_0\geq 2$ such that every set $P$ of $n\geq n_0$ planar points in general position (no three collinear) determines at least $n/2^{C\sqrt{\log_2 n}}$ pairwise properly crossing segments. Each segment has both endpoints in $P$. The condition is pairwise: the intersection of each pair is a single point in the relative interior of both segments. It does not require a point common to the whole family.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](../proper-crossing-conflict-graph.md), for the crossing relation on segments with endpoints in $P$.

## Proof depends on

The proof uses two separated endpoint sets with few incomparable pairs in their opposite-set orders. Ordered blocks of the endpoint sets allow a recursion in which segments selected in different block pairs cross independently of their representatives. The input is a complete geometric graph; the proof of this case uses its own recurrence.

## Expansion

The [proof roadmap](README.md) separates the ordered-block lemma and the complete-graph recursion. State the separation and avoidance requirements on the initial pair, the inheritance of the avoidance bound for the block pairs, and the crossing conclusion **between** pairs of blocks. Preserve the quantitative loss when choosing the recursion depth in Theorem 1.1(i).

## Sources

- J. Pach, N. Rubin, and G. Tardos, [*Planar point sets determine many pairwise crossing segments*](https://doi.org/10.1016/j.aim.2021.107779), *Advances in Mathematics* 386 (2021), 107779, Theorem 1.1(i) and §§2–3.
- T. Antić, M. Balko, and B. Vogtenhuber, [*Crossing and Non-Crossing Families*](https://doi.org/10.4230/LIPIcs.GD.2025.19), GD 2025, the definition of crossing in §1 and Theorem 1.
