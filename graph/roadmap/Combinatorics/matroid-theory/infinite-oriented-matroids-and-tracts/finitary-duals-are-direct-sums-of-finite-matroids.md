# Dual finitarity via finite summands

**Setting.** Matroids are as in [matroids given by rank functions](../representability-of-matroids/matroids-given-by-rank-functions.md), on a possibly infinite ground set. A matroid is *finitary* when every circuit is finite. Its *dual* has the same ground set and the complements of its bases as bases, and a *cocircuit* is a circuit of the dual. The *direct sum* of matroids on disjoint ground sets is the matroid on their union whose independent sets are the unions of independent sets of the summands. The *uniform matroid of rank $k$* on a ground set has as its independent sets the subsets of size at most $k$.

**Theorem.** Let $M$ be finitary. Its dual is finitary if and only if $M$ can be written as a direct sum in which every summand has a finite ground set.

For a uniform matroid of positive finite rank $k$ on an infinite ground set, the complements of the cocircuits are exactly the sets of cardinality $k-1$. Thus every cocircuit is infinite. In rank zero there are no cocircuits.

## Depends on

- [Matroids given by rank functions](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Proof depends on

Not broken down here.

## Expansion

The source reports this result, crediting Las Vergnas and Bean, and does not prove it. Carrying it needs a source that proves it: the original papers, or a later treatment that establishes rather than cites it. The cocircuits of the infinite uniform matroid, by contrast, are settled in the source's own Introduction.

## Sources

- H. Bruhn, R. Diestel, M. Kriesell, R. Pendavingh and P. Wollan, "Axioms for infinite matroids", *Advances in Mathematics* 239 (2013), 18–46, doi:[10.1016/j.aim.2013.01.011](https://doi.org/10.1016/j.aim.2013.01.011); read in [arXiv:1003.3919v3](https://arxiv.org/abs/1003.3919v3), whose numbering is used, the published text not having been checked: Introduction (uniform example); §2.1 (classification).
- M. Las Vergnas, "Sur la dualité en théorie des matroïdes", in *Théorie des Matroïdes*, Lecture Notes in Mathematics 211 (1971), 67–85 (not consulted).
- D. W. T. Bean, "A connected finitary co-finitary matroid is finite", *Proceedings of the Seventh Southeastern Conference on Combinatorics, Graph Theory and Computing*, Congressus Numerantium 17 (1976), 115–119 (not consulted).
