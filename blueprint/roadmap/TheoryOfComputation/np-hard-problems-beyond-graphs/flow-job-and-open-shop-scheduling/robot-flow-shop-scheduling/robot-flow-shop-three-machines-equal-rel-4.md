# THREE-MACHINE ROBOT FLOW SHOP WITH EQUAL PROCESSING TIMES AND RELEASE DATES, MAKESPAN is NP-complete

The decision problem THREE-MACHINE ROBOT FLOW SHOP WITH EQUAL PROCESSING TIMES AND RELEASE DATES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAKESPAN WITH RELEASE DATES `F3;R1|p_ij=p;t_ik;r_i|C_max` belongs to NP](robot-flow-shop-three-machines-equal-rel-4-2.md), and [SAT reduces to ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAKESPAN WITH RELEASE DATES `F3;R1|p_ij=p;t_ik;r_i|C_max`](sat-dec-poly-many-one-red-robot-flow-sho-4.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [THREE-MACHINE ROBOT FLOW SHOP WITH EQUAL PROCESSING TIMES AND RELEASE DATES, MAKESPAN as a decision problem](robot-flow-shop-three-machines-equal-rel-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAKESPAN WITH RELEASE DATES `F3;R1|p_ij=p;t_ik;r_i|C_max` belongs to NP](robot-flow-shop-three-machines-equal-rel-4-2.md)
- [SAT reduces to ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAKESPAN WITH RELEASE DATES `F3;R1|p_ij=p;t_ik;r_i|C_max`](sat-dec-poly-many-one-red-robot-flow-sho-4.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Knust, *Shop-scheduling problems with transportation*, PhD thesis, Universität Osnabrück (1999) (not available; the result is recorded by Brucker and Knust).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class `f_1ro` (flow-shop problems with transportation times and a single robot), entry `F3;R1|p_ij=p;t_ik;r_i|C_max` (minimal NP-hard in the strong sense, citing Knust 1999).
- J. Hurink and S. Knust, "Makespan minimization for flow-shop problems with transportation times and a single robot", Discrete Applied Mathematics 112 (2001), 199-216, doi:10.1016/S0166-218X(00)00316-4 (the robot model).
