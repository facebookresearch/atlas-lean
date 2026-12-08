# THREE-MACHINE MULTI-PURPOSE JOB SHOP WITH THREE JOBS, TOTAL COMPLETION TIME is NP-complete

The decision problem THREE-MACHINE MULTI-PURPOSE JOB SHOP WITH THREE JOBS, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|n=3|ΣC_i` belongs to NP](multi-purpose-job-shop-three-jobs-total-3-2.md), and [SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|n=3|ΣC_i`](sat-dec-poly-many-one-red-multi-purpose.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-MACHINE MULTI-PURPOSE JOB SHOP WITH THREE JOBS, TOTAL COMPLETION TIME as a decision problem](multi-purpose-job-shop-three-jobs-total-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|n=3|ΣC_i` belongs to NP](multi-purpose-job-shop-three-jobs-total-3-2.md)
- [SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|n=3|ΣC_i`](sat-dec-poly-many-one-red-multi-purpose.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Yu. N. Sotskov and N. V. Shakhlevich, "NP-hardness of shop-scheduling problems with three jobs", Discrete Applied Mathematics 59 (1995), 237-266, doi:10.1016/0166-218X(95)80004-N.
- recorded in P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/ (shop problems with multipurpose machines: `JMPM3|n=3|ΣC_i`, minimal NP-hard in the ordinary sense, Sotskov and Shakhlevich (1995)).
- P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Chapter 10 (the MPM job shop model).
