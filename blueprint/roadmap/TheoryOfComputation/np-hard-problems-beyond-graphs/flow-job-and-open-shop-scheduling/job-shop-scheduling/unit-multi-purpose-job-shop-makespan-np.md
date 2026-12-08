# THREE-MACHINE UNIT-TIME MULTI-PURPOSE JOB SHOP, MAKESPAN is NP-complete

The decision problem THREE-MACHINE UNIT-TIME MULTI-PURPOSE JOB SHOP, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|p_ij=1|C_max` belongs to NP](unit-multi-purpose-job-shop-makespan-mem.md), and [SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|p_ij=1|C_max`](sat-dec-poly-many-one-red-unit-multi-pur.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-MACHINE UNIT-TIME MULTI-PURPOSE JOB SHOP, MAKESPAN as a decision problem](unit-multi-purpose-job-shop-makespan-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|p_ij=1|C_max` belongs to NP](unit-multi-purpose-job-shop-makespan-mem.md)
- [SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|p_ij=1|C_max`](sat-dec-poly-many-one-red-unit-multi-pur.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 242, problem [SS18] JOB-SHOP SCHEDULING, comment (equal task lengths, `m = 3`).
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Computational complexity of discrete optimization problems", Annals of Discrete Mathematics 4 (1979), 121-140, doi:10.1016/S0167-5060(08)70821-5.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification, class `mpm_shop` (shop problems with multi-purpose machines), Universität Osnabrück.
