# STORAGE-TIME SEQUENCING is NP-complete

The decision problem STORAGE-TIME SEQUENCING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STORAGE-TIME SEQUENCING belongs to NP](storage-time-sequencing-mem-np.md), and [SAT reduces to STORAGE-TIME SEQUENCING](sat-dec-poly-many-one-red-storage-time-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [STORAGE-TIME SEQUENCING as a decision problem](storage-time-sequencing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STORAGE-TIME SEQUENCING belongs to NP](storage-time-sequencing-mem-np.md)
- [SAT reduces to STORAGE-TIME SEQUENCING](sat-dec-poly-many-one-red-storage-time-s.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, entry MINIMUM STORAGE-TIME SEQUENCING (the instance, schedule and storage-time measure).
- S. Rao and A. W. Richa, "New approximation techniques for some linear ordering problems", SIAM Journal on Computing 34(2) (2005), 388-404, doi:10.1137/S0097539702413197 (records minimum storage-time product as NP-hard).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT43] DIRECTED OPTIMAL LINEAR ARRANGEMENT (the special case of unit lengths and weights, up to the additive constant `|E|`).
