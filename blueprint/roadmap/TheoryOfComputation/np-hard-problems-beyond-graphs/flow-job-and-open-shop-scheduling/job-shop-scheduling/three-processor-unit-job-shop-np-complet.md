# THREE-PROCESSOR UNIT-LENGTH JOB-SHOP SCHEDULING is NP-complete

The decision problem THREE-PROCESSOR UNIT-LENGTH JOB-SHOP SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors when every task has length `1` (`J3|p_ij=1|C_max`)](part-01/three-processor-unit-job-shop-mem-np.md), and [SAT reduces to JOB-SHOP SCHEDULING with `m = 3` processors when every task has length `1` (`J3|p_ij=1|C_max`)](part-01/sat-dec-poly-many-one-red-three-processo-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-PROCESSOR UNIT-LENGTH JOB-SHOP SCHEDULING as a decision problem](three-processor-unit-job-shop-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors when every task has length `1` (`J3|p_ij=1|C_max`)](part-01/three-processor-unit-job-shop-mem-np.md)
- [SAT reduces to JOB-SHOP SCHEDULING with `m = 3` processors when every task has length `1` (`J3|p_ij=1|C_max`)](part-01/sat-dec-poly-many-one-red-three-processo-5.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 242, problem [SS18] JOB-SHOP SCHEDULING, comment: "If in the nonpreemptive case all tasks have the same length, the problem is NP-complete for `m = 3`".
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Computational complexity of discrete optimization problems", Annals of Discrete Mathematics 4 (1979), 121-140, doi:10.1016/S0167-5060(08)70821-5 (cited by Garey and Johnson as [Lenstra and Rinnooy Kan, 1978b]).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class `j_nop`, entry `J3|p_ij=1|C_max` (minimal NP-hard in the strong sense, citing Lenstra and Rinnooy Kan 1979).
