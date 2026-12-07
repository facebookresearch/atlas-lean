# MULTI-PURPOSE MACHINE OPEN SHOP WITH THREE JOBS, MAKESPAN is NP-complete

The decision problem MULTI-PURPOSE MACHINE OPEN SHOP WITH THREE JOBS, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`OMPM|n = 3|C_max` belongs to NP](multipurpose-open-shop-three-jobs-mem-np.md), and [SAT reduces to `OMPM|n = 3|C_max`](sat-dec-poly-many-one-red-multipurpose-o.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTI-PURPOSE MACHINE OPEN SHOP WITH THREE JOBS, MAKESPAN as a decision problem](multipurpose-open-shop-three-jobs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`OMPM|n = 3|C_max` belongs to NP](multipurpose-open-shop-three-jobs-mem-np.md)
- [SAT reduces to `OMPM|n = 3|C_max`](sat-dec-poly-many-one-red-multipurpose-o.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (the MPM open-shop model; Section 10.2: "Proceeding as for problem JMPM2|n = 3|C_max, FMPM|n = 3|C_max and OMPM|n = 3|C_max can be shown to be NP-hard").
- T. Gonzalez and S. Sahni, "Open shop scheduling to minimize finish time", Journal of the ACM 23 (1976), 665-679, doi:10.1145/321978.321985.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multipurpose machines", which lists `OMPM|n = 3|C_max` as minimal NP-hard with the attribution to Gonzalez and Sahni (1976).
