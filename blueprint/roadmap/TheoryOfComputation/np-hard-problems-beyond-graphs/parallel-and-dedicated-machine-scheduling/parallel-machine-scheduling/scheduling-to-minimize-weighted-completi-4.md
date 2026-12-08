# SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME is NP-complete

The decision problem SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP](part-02/scheduling-to-minimize-weighted-completi-4-2.md), and [SAT reduces to SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME](part-02/sat-dec-poly-many-one-red-scheduling-to.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME as a decision problem](scheduling-to-minimize-weighted-completi-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP](part-02/scheduling-to-minimize-weighted-completi-4-2.md)
- [SAT reduces to SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME](part-02/sat-dec-poly-many-one-red-scheduling-to.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS13] SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME.
- J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X.
