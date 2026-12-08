# b-BALANCED CUT is NP-complete

The decision problem b-BALANCED CUT belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [B-BALANCED CUT belongs to NP](b-balanced-cut-mem-np.md), and [SAT reduces to B-BALANCED CUT](sat-dec-poly-many-one-red-b-balanced-cut.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [b-BALANCED CUT as a decision problem](b-balanced-cut-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [B-BALANCED CUT belongs to NP](b-balanced-cut-mem-np.md)
- [SAT reduces to B-BALANCED CUT](sat-dec-poly-many-one-red-b-balanced-cut.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, entry MINIMUM B-BALANCED CUT.
- M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems", Theoretical Computer Science 1 (1976), 237-267, doi:10.1016/0304-3975(76)90059-1.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND17] MINIMUM CUT INTO BOUNDED SETS, comment.
- T. N. Bui and C. Jones, "Finding good approximate vertex and edge partitions is NP-hard", Information Processing Letters 42 (1992), 153-159, doi:10.1016/0020-0190(92)90140-Q.
