# TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME is NP-complete

The decision problem TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME (`J2||ΣC_i`) belongs to NP](two-processor-job-shop-mean-flow-time-me.md), and [SAT reduces to TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME (`J2||ΣC_i`)](sat-dec-poly-many-one-red-two-processor.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME as a decision problem](two-processor-job-shop-mean-flow-time-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME (`J2||ΣC_i`) belongs to NP](two-processor-job-shop-mean-flow-time-me.md)
- [SAT reduces to TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME (`J2||ΣC_i`)](sat-dec-poly-many-one-red-two-processor.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS18] JOB-SHOP SCHEDULING (the parent problem) and problem [SS15] FLOW-SHOP SCHEDULING, p. 241 (comment: with a bound `K` on the sum of the completion times in place of the deadline, the problem is NP-complete in the strong sense even if `m = 2`).
- M. R. Garey, D. S. Johnson and R. Sethi, "The complexity of flowshop and jobshop scheduling", Mathematics of Operations Research 1 (1976), 117-129, doi:10.1287/moor.1.2.117.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class `j_nop`, entry `J2||ΣC_i` (minimal NP-hard in the strong sense, citing Garey, Johnson and Sethi 1976).
