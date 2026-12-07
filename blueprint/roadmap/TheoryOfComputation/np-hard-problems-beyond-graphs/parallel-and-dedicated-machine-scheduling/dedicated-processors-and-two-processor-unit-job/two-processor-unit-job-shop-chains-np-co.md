# TWO-PROCESSOR UNIT-TIME JOB SHOP WITH CHAINS is NP-complete

The decision problem TWO-PROCESSOR UNIT-TIME JOB SHOP WITH CHAINS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [JOB SHOP J2|chains;p_ij=1|Cmax belongs to NP](two-processor-unit-job-shop-chains-mem-n.md), and [SAT reduces to JOB SHOP J2|chains;p_ij=1|Cmax](sat-dec-poly-many-one-red-two-processor-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-PROCESSOR UNIT-TIME JOB SHOP WITH CHAINS as a decision problem](two-processor-unit-job-shop-chains-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [JOB SHOP J2|chains;p_ij=1|Cmax belongs to NP](two-processor-unit-job-shop-chains-mem-n.md)
- [SAT reduces to JOB SHOP J2|chains;p_ij=1|Cmax](sat-dec-poly-many-one-red-two-processor-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, table "Job-shop problems without preemption" (`J2|chains; pᵢⱼ = 1|C_max`, minimal NP-hard in the strong sense, credited to V. G. Timkovsky, "On the complexity of scheduling an arbitrary system", Soviet Journal of Computer and Systems Sciences 23(5) (1985), 46-52; that paper was not available).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS18] JOB-SHOP SCHEDULING (the parent problem).
