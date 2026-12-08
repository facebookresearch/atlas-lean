# TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME is NP-complete

The decision problem TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME belongs to NP](two-processor-no-wait-job-shop-total-com-3-2.md), and [SAT reduces to TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME](sat-dec-poly-many-one-red-two-processor-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME as a decision problem](two-processor-no-wait-job-shop-total-com-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME belongs to NP](two-processor-no-wait-job-shop-total-com-3-2.md)
- [SAT reduces to TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME](sat-dec-poly-many-one-red-two-processor-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. Röck, "Some new results in flow shop scheduling", Zeitschrift für Operations Research 28 (1984), 1-16, doi:10.1007/BF01919082 (the two-processor no-wait flow shop with total completion time, `F2|no-wait|∑ C_i`, is NP-hard in the strong sense; it is the special case of this problem in which every job has a task on processor 1 followed by a task on processor 2).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class table "Job-shop problems with nowait" (`J2|no-wait|∑ C_i`: minimal NP-hard in the strong sense, Röck (1984)).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problems [SS18] JOB-SHOP SCHEDULING and [SS16] NO-WAIT FLOW-SHOP SCHEDULING (definitions; the comment to [SS16] states the sum bound `K` and the no-wait versions of JOB-SHOP SCHEDULING).
