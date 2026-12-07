# MULTI-PURPOSE MACHINE JOB SHOP WITH THREE JOBS is NP-complete

The decision problem MULTI-PURPOSE MACHINE JOB SHOP WITH THREE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|n=3|C_max` belongs to NP](multi-purpose-job-shop-three-jobs-mem-np.md), and [SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|n=3|C_max`](sat-dec-poly-many-one-red-multi-purpose-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTI-PURPOSE MACHINE JOB SHOP WITH THREE JOBS as a decision problem](multi-purpose-job-shop-three-jobs-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|n=3|C_max` belongs to NP](multi-purpose-job-shop-three-jobs-mem-np.md)
- [SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|n=3|C_max`](sat-dec-poly-many-one-red-multi-purpose-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Chapter 10 (the MPM job shop model, and the statement that the MPM job shop problem with two machines and three jobs is NP-hard, attributed to W. Meyer, *Geometrische Methoden zur Lösung von Job-Shop Problemen und deren Verallgemeinerungen*, PhD thesis, Universität Osnabrück (1992)).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/ (shop problems with multipurpose machines: `JMPM2|n=3|C_max`, minimal NP-hard in the ordinary sense and maximal pseudopolynomially solvable, citing B. Jurisch, Discrete Applied Mathematics 58 (1995), 145-156, doi:10.1016/0166-218X(93)E0124-H, and Meyer (1992)).
