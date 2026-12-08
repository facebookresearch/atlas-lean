# TWO-MACHINE UNIT-TIME ROBOT FLOW SHOP WITH RELEASE DATES, TOTAL COMPLETION TIME is NP-complete

The decision problem TWO-MACHINE UNIT-TIME ROBOT FLOW SHOP WITH RELEASE DATES, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [F2;R1|p_ij=1;t_i;r_i|ΣC_i belongs to NP](robot-flow-shop-unit-release-total-compl-3-2.md), and [SAT reduces to F2;R1|p_ij=1;t_i;r_i|ΣC_i](sat-dec-poly-many-one-red-robot-flow-sho-11.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE UNIT-TIME ROBOT FLOW SHOP WITH RELEASE DATES, TOTAL COMPLETION TIME as a decision problem](robot-flow-shop-unit-release-total-compl-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [F2;R1|p_ij=1;t_i;r_i|ΣC_i belongs to NP](robot-flow-shop-unit-release-total-compl-3-2.md)
- [SAT reduces to F2;R1|p_ij=1;t_i;r_i|ΣC_i](sat-dec-poly-many-one-red-robot-flow-sho-11.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification, class `f_1ro` (flow-shop problems with transportation times and a single robot), Universität Osnabrück (last update 2004), entry `F2;R1|p_ij=1;t_i;r_i|ΣC_i` (minimal NP-hard, strongly), citing S. Knust, *Shop-scheduling problems with transportation*, PhD thesis, Universität Osnabrück, Fachbereich Mathematik/Informatik (1999) (the thesis text was not available).
- robot model: J. Hurink and S. Knust, "Makespan minimization for flow-shop problems with transportation times and a single robot", Discrete Applied Mathematics 112 (2001), 199-216, doi:10.1016/S0166-218X(00)00316-4.
