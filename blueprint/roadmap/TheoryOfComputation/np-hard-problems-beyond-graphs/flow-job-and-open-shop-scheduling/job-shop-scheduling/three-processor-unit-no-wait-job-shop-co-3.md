# THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME is NP-complete

The decision problem THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME belongs to NP](part-01/three-processor-unit-no-wait-job-shop-co-3-2.md), and [SAT reduces to THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME](part-01/sat-dec-poly-many-one-red-three-processo-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME as a decision problem](three-processor-unit-no-wait-job-shop-co-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME belongs to NP](part-01/three-processor-unit-no-wait-job-shop-co-3-2.md)
- [SAT reduces to THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME](part-01/sat-dec-poly-many-one-red-three-processo-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. Sriskandarajah and P. Ladet, "Some no-wait shops scheduling problems: complexity aspect", European Journal of Operational Research 24 (1986), 424-438, doi:10.1016/0377-2217(86)90036-6 (`n/3/J, no-wait, pᵢⱼ = 1/F` is NP-hard; in three-field notation `J3|pᵢⱼ = 1; no-wait|∑ Cᵢ`).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, table "Job-shop problems with no-wait" (`J3|pᵢⱼ = 1; no-wait|∑ Cᵢ`, minimal NP-hard, credited to Sriskandarajah and Ladet 1986).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS18] JOB-SHOP SCHEDULING (the parent problem).
