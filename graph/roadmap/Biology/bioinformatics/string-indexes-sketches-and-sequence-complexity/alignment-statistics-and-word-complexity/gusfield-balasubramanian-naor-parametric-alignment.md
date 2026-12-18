# Gusfield-Balasubramanian-Naor parametric sequence alignment

For two sequences of length n and alignment scores depending on mismatch and gap weights, the parameter plane splits into convex polygons on each of which one alignment is optimal, and there are only O(n^(2/3)) such polygons.

Let $s,t$ be strings of length at most $n$. For an alignment $\mathcal A$ let $w(\mathcal A),x(\mathcal A),y(\mathcal A)$ be its numbers of matches, mismatches and indels, and for parameters $(\alpha,\beta)\in\mathbb R_{\ge0}^2$ score it by $w(\mathcal A)-\alpha\,x(\mathcal A)-\beta\,y(\mathcal A)$. Partition the parameter quadrant into maximal regions on which the set of optimal alignments is constant.

**Theorem (Gusfield–Balasubramanian–Naor, 1994).** Under the hypotheses above, the regions are convex polygons, and their number is

$$
O\big(n^{2/3}\big),
$$

uniformly in the alphabet; the decomposition can be computed efficiently by repeated optimal-alignment computations, and the bound comes from counting the distinct optimal vectors $(w,x,y)$, which are lattice points on a convex curve.

## Depends on

- [Longest common subsequence length is a Needleman–Wunsch instance](../../sequence-alignment/pairwise-sequence-alignment/longest-common-subsequence-length-eq-nw.md)

## Proof depends on

- [Longest common subsequence length is a Needleman–Wunsch instance](../../sequence-alignment/pairwise-sequence-alignment/longest-common-subsequence-length-eq-nw.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Parametric alignment score as a piecewise-linear function of parameters.
2. Counting distinct optimal (match, mismatch, gap) vectors via lattice-point arguments.
3. O(n^{2/3}) bound on the number of regions and computation of the decomposition.

## Sources

- [D. Gusfield, K. Balasubramanian and D. Naor, *Parametric optimization of sequence alignment*, Algorithmica (1994)](https://doi.org/10.1007/bf01185430)
