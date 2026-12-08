# TWO-MACHINE ROBOT FLOW SHOP WITH EQUAL PROCESSING TIMES, MAKESPAN is NP-complete

The decision problem TWO-MACHINE ROBOT FLOW SHOP WITH EQUAL PROCESSING TIMES, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [F2;R1|p_ij=p;t_j|C_max belongs to NP](robot-flow-shop-equal-processing-mem-np.md), and [SAT reduces to F2;R1|p_ij=p;t_j|C_max](sat-dec-poly-many-one-red-robot-flow-sho-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE ROBOT FLOW SHOP WITH EQUAL PROCESSING TIMES, MAKESPAN as a decision problem](robot-flow-shop-equal-processing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [F2;R1|p_ij=p;t_j|C_max belongs to NP](robot-flow-shop-equal-processing-mem-np.md)
- [SAT reduces to F2;R1|p_ij=p;t_j|C_max](sat-dec-poly-many-one-red-robot-flow-sho-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Hurink and S. Knust, "Makespan minimization for flow-shop problems with transportation times and a single robot", Discrete Applied Mathematics 112 (2001), 199-216, doi:10.1016/S0166-218X(00)00316-4 (Theorem 2: strongly NP-hard).
