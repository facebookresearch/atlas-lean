# MATCHING CUT FOR PLANAR GRAPHS is NP-complete

The decision problem MATCHING CUT FOR PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MATCHING CUT on planar graphs belongs to NP](planar-matching-cut-mem-np.md), and [SAT reduces to MATCHING CUT on planar graphs](sat-dec-poly-many-one-red-planar-matchin.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MATCHING CUT FOR PLANAR GRAPHS as a decision problem](planar-matching-cut-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MATCHING CUT on planar graphs belongs to NP](planar-matching-cut-mem-np.md)
- [SAT reduces to MATCHING CUT on planar graphs](sat-dec-poly-many-one-red-planar-matchin.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Bonsma, "The complexity of the matching-cut problem for planar graphs and other graph classes", Journal of Graph Theory 62 (2009), 109-126, doi:10.1002/jgt.20390.
