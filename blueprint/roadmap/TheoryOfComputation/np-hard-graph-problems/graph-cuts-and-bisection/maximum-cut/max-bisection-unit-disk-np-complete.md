# MAXIMUM BISECTION on unit disk graphs is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a list $P$ of distinct points of the plane with rational coordinates (the centers of disks of diameter $1$), the edge list $E$ of the unit disk graph of $P$ on the vertices $0, \dots, |P| - 1$ (two distinct points are adjacent exactly when they are at Euclidean distance at most $1$), and a bound $K > 0$, decide whether the vertices split into two parts of sizes $\lfloor |P| / 2 \rfloor$ and $\lceil |P| / 2 \rceil$ with at least $K$ edges between them.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM BISECTION on unit disk graphs belongs to NP](max-bisection-unit-disk-mem-np.md), and [SAT reduces to MAXIMUM BISECTION on unit disk graphs](sat-dec-poly-many-one-red-max-bisection.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM BISECTION on unit disk graphs as a decision problem](max-bisection-unit-disk-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM BISECTION on unit disk graphs belongs to NP](max-bisection-unit-disk-mem-np.md)
- [SAT reduces to MAXIMUM BISECTION on unit disk graphs](sat-dec-poly-many-one-red-max-bisection.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Díaz and M. Kamiński, "MAX-CUT and MAX-BISECTION are NP-hard on unit disk graphs", Theoretical Computer Science 377 (2007), 271-276, doi:10.1016/j.tcs.2007.02.013 (preprint arXiv:cs/0609128), Corollary 11.
- ISGCI, class "unit disk" (gc_389), problem Maximum bisection, NP-complete.
