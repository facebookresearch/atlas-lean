# TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS is NP-complete

The decision problem TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS belongs to NP](two-processor-unit-no-wait-job-shop-chai-4-2.md), and [SAT reduces to TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS](sat-dec-poly-many-one-red-two-processor-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS as a decision problem](two-processor-unit-no-wait-job-shop-chai-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS belongs to NP](two-processor-unit-no-wait-job-shop-chai-4-2.md)
- [SAT reduces to TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS](sat-dec-poly-many-one-red-two-processor-5.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?", Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8 (`J2|chains, pᵢⱼ = 1, no-wait|∑ Cⱼ` is NP-hard in the strong sense).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, table "Job-shop problems with no-wait" (`J2|chains; pᵢⱼ = 1; no-wait|∑ Cᵢ`, minimal NP-hard, credited to Timkovsky 1998).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS18] JOB-SHOP SCHEDULING (the parent problem).
