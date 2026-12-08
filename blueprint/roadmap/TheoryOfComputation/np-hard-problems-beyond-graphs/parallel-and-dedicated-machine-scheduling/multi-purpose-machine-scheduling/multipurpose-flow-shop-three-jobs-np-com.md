# MULTI-PURPOSE MACHINE FLOW SHOP WITH THREE JOBS, MAKESPAN is NP-complete

The decision problem MULTI-PURPOSE MACHINE FLOW SHOP WITH THREE JOBS, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`FMPM|n = 3|C_max` belongs to NP](multipurpose-flow-shop-three-jobs-mem-np.md), and [SAT reduces to `FMPM|n = 3|C_max`](sat-dec-poly-many-one-red-multipurpose-f.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTI-PURPOSE MACHINE FLOW SHOP WITH THREE JOBS, MAKESPAN as a decision problem](multipurpose-flow-shop-three-jobs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`FMPM|n = 3|C_max` belongs to NP](multipurpose-flow-shop-three-jobs-mem-np.md)
- [SAT reduces to `FMPM|n = 3|C_max`](sat-dec-poly-many-one-red-multipurpose-f.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (the MPM flow-shop model; Section 10.2: "Proceeding as for problem JMPM2|n = 3|C_max, FMPM|n = 3|C_max and OMPM|n = 3|C_max can be shown to be NP-hard").
- P. Brucker, B. Jurisch and A. Krämer, "Complexity of scheduling problems with multi-purpose machines", Annals of Operations Research 70 (1997), 57-73, doi:10.1023/A:1018950911030.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multipurpose machines", which lists `FMPM|n = 3|C_max` as NP-hard with the attribution to Brucker, Jurisch and Krämer (1997).
