# PARALLEL MACHINES WITH RELEASE DATES, MAKESPAN is NP-complete

For every natural number $m_0 \ge 2$, the decision problem PARALLEL MACHINES WITH RELEASE DATES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPROCESSOR SCHEDULING WITH RELEASE DATES belongs to NP for every fixed number `m ≥ 2` of processors (`Pm|r_i|Cmax`)](part-01/parallel-fixed-machines-release-dates-ma-4-2.md), and [SAT reduces to MULTIPROCESSOR SCHEDULING WITH RELEASE DATES for every fixed number `m ≥ 2` of processors (`Pm|r_i|Cmax`)](part-01/sat-dec-poly-many-one-red-parallel-fixed.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PARALLEL MACHINES WITH RELEASE DATES, MAKESPAN as a decision problem](parallel-fixed-machines-release-dates-ma-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIPROCESSOR SCHEDULING WITH RELEASE DATES belongs to NP for every fixed number `m ≥ 2` of processors (`Pm|r_i|Cmax`)](part-01/parallel-fixed-machines-release-dates-ma-4-2.md)
- [SAT reduces to MULTIPROCESSOR SCHEDULING WITH RELEASE DATES for every fixed number `m ≥ 2` of processors (`Pm|r_i|Cmax`)](part-01/sat-dec-poly-many-one-red-parallel-fixed.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X (Theorem 3(a) for `m = 2`, Theorem 1(c) for `m ≥ 2`).
- E. L. Lawler, J. K. Lenstra, A. H. G. Rinnooy Kan and D. B. Shmoys, "Sequencing and scheduling: algorithms and complexity", in *Logistics of Production and Inventory*, Handbooks in Operations Research and Management Science 4, North-Holland (1993), 445-522, doi:10.1016/S0927-0507(05)80189-6.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück (`Pm|r_i|C_max`, maximal pseudo-polynomially solvable, citing Lawler et al.).
