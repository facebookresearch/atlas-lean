# THREE-PROCESSOR JOB-SHOP SCHEDULING WITH EQUAL TASK LENGTHS is NP-complete

The decision problem THREE-PROCESSOR JOB-SHOP SCHEDULING WITH EQUAL TASK LENGTHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors when all tasks have the same length](part-01/three-processor-equal-length-job-shop-me.md), and [SAT reduces to JOB-SHOP SCHEDULING with `m = 3` processors when all tasks have the same length](part-01/sat-dec-poly-many-one-red-three-processo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-PROCESSOR JOB-SHOP SCHEDULING WITH EQUAL TASK LENGTHS as a decision problem](three-processor-equal-length-job-shop-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors when all tasks have the same length](part-01/three-processor-equal-length-job-shop-me.md)
- [SAT reduces to JOB-SHOP SCHEDULING with `m = 3` processors when all tasks have the same length](part-01/sat-dec-poly-many-one-red-three-processo.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 242, problem [SS18] JOB-SHOP SCHEDULING, comment: "If in the nonpreemptive case all tasks have the same length, the problem is NP-complete for `m = 3`".
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Computational complexity of discrete optimization problems", Annals of Discrete Mathematics 4 (1979), 121-140, doi:10.1016/S0167-5060(08)70821-5 (cited by Garey and Johnson as [Lenstra and Rinnooy Kan, 1978b]).
