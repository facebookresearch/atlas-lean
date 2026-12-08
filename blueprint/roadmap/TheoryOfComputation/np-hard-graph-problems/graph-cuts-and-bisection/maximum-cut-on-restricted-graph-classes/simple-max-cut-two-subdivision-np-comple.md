# MAXIMUM CUT ON 2-SUBDIVISIONS is NP-complete

The decision problem MAXIMUM CUT ON 2-SUBDIVISIONS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMPLE MAX CUT on 2-subdivision graphs belongs to NP](simple-max-cut-two-subdivision-mem-np.md), and [SAT reduces to SIMPLE MAX CUT on 2-subdivision graphs](sat-dec-poly-many-one-red-simple-max-cut-15.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM CUT ON 2-SUBDIVISIONS as a decision problem](simple-max-cut-two-subdivision-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMPLE MAX CUT on 2-subdivision graphs belongs to NP](simple-max-cut-two-subdivision-mem-np.md)
- [SAT reduces to SIMPLE MAX CUT on 2-subdivision graphs](sat-dec-poly-many-one-red-simple-max-cut-15.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND16] MAX CUT, comment ("Remains NP-complete if `w(e) = 1` for all `e ∈ E` (the SIMPLE MAX CUT problem)").
- M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems", Theoretical Computer Science 1(3) (1976), 237-267, doi:10.1016/0304-3975(76)90059-1 (SIMPLE MAX CUT).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "2-subdivision" (gc_472, https://www.graphclasses.org/classes/gc_472.html), problem Maximum cut: NP-complete, reference [1648] (a note communicated by P. Irzhavski, section "Maximum cut").
