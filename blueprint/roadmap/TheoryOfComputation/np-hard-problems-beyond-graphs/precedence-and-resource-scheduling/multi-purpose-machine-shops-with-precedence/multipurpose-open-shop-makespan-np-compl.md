# MULTI-PURPOSE MACHINE OPEN SHOP, MAKESPAN is NP-complete

The decision problem MULTI-PURPOSE MACHINE OPEN SHOP, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`OMPM||C_max` belongs to NP](multipurpose-open-shop-makespan-mem-np.md), and [SAT reduces to `OMPM||C_max`](sat-dec-poly-many-one-red-multipurpose-o.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTI-PURPOSE MACHINE OPEN SHOP, MAKESPAN as a decision problem](multipurpose-open-shop-makespan-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`OMPM||C_max` belongs to NP](multipurpose-open-shop-makespan-mem-np.md)
- [SAT reduces to `OMPM||C_max`](sat-dec-poly-many-one-red-multipurpose-o.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (the MPM open-shop model).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class "Shop problems with multipurpose machines" (`OMPM||C_max`, minimal NP-hard in the strong sense, credited to an unpublished result of J. K. Lenstra).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS14] OPEN-SHOP SCHEDULING (the case `μ_j = {M_j}`; comment: "NP-complete in the strong sense for m arbitrary [Lenstra, 1977]").
- T. Gonzalez and S. Sahni, "Open shop scheduling to minimize finish time", Journal of the ACM 23 (1976), 665-679, doi:10.1145/321978.321985.
