# THREE-PROCESSOR JOB-SHOP SCHEDULING WITH THREE JOBS is NP-complete

The decision problem THREE-PROCESSOR JOB-SHOP SCHEDULING WITH THREE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors and three jobs (`J3|n=3|C_max`)](part-01/three-processor-job-shop-three-jobs-mem.md), and [SAT reduces to JOB-SHOP SCHEDULING with `m = 3` processors and three jobs (`J3|n=3|C_max`)](part-01/sat-dec-poly-many-one-red-three-processo-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-PROCESSOR JOB-SHOP SCHEDULING WITH THREE JOBS as a decision problem](three-processor-job-shop-three-jobs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors and three jobs (`J3|n=3|C_max`)](part-01/three-processor-job-shop-three-jobs-mem.md)
- [SAT reduces to JOB-SHOP SCHEDULING with `m = 3` processors and three jobs (`J3|n=3|C_max`)](part-01/sat-dec-poly-many-one-red-three-processo-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS18] JOB-SHOP SCHEDULING (the parent problem).
- Yu. N. Sotskov and N. V. Shakhlevich, "NP-hardness of shop-scheduling problems with three jobs", Discrete Applied Mathematics 59 (1995), 237-266, doi:10.1016/0166-218X(95)80004-N.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class `j_nop`, entry `J3|n=3|C_max` (minimal NP-hard in the ordinary sense, citing Sotskov and Shakhlevich 1995).
