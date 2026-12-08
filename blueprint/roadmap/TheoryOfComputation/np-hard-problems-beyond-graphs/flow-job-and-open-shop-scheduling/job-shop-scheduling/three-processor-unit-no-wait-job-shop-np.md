# THREE-PROCESSOR UNIT-LENGTH NO-WAIT JOB-SHOP SCHEDULING is NP-complete

The decision problem THREE-PROCESSOR UNIT-LENGTH NO-WAIT JOB-SHOP SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP SCHEDULING (`J3|p_ij=1;no-wait|C_max`) belongs to NP](part-01/three-processor-unit-no-wait-job-shop-me.md), and [SAT reduces to THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP SCHEDULING (`J3|p_ij=1;no-wait|C_max`)](part-01/sat-dec-poly-many-one-red-three-processo-7.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-PROCESSOR UNIT-LENGTH NO-WAIT JOB-SHOP SCHEDULING as a decision problem](three-processor-unit-no-wait-job-shop-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP SCHEDULING (`J3|p_ij=1;no-wait|C_max`) belongs to NP](part-01/three-processor-unit-no-wait-job-shop-me.md)
- [SAT reduces to THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP SCHEDULING (`J3|p_ij=1;no-wait|C_max`)](part-01/sat-dec-poly-many-one-red-three-processo-7.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS18] JOB-SHOP SCHEDULING (the parent problem) and problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING (the no-wait condition `σᵢ₊₁(j) = σᵢ(j) + l(tᵢ[j])`).
- C. Sriskandarajah and P. Ladet, "Some no-wait shops scheduling problems: complexity aspect", European Journal of Operational Research 24 (1986), 424-438, doi:10.1016/0377-2217(86)90036-6.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class `j_now`, entry `J3|p_ij=1;no-wait|C_max` (minimal NP-hard in the strong sense, citing Sriskandarajah and Ladet 1986).
