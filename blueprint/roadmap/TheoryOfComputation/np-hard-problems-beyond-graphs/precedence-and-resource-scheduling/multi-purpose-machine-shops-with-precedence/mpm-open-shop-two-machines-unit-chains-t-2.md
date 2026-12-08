# TWO-MACHINE MULTI-PURPOSE OPEN SHOP WITH UNIT TIMES AND CHAINS, MINIMIZING TOTAL TARDINESS is NP-complete

The decision problem TWO-MACHINE MULTI-PURPOSE OPEN SHOP WITH UNIT TIMES AND CHAINS, MINIMIZING TOTAL TARDINESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MPM OPEN SHOP OMPM2|chains;p_ij=1|ΣT_i belongs to NP](mpm-open-shop-two-machines-unit-chains-t-2-2.md), and [SAT reduces to MPM OPEN SHOP OMPM2|chains;p_ij=1|ΣT_i](sat-dec-poly-many-one-red-mpm-open-shop-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE MULTI-PURPOSE OPEN SHOP WITH UNIT TIMES AND CHAINS, MINIMIZING TOTAL TARDINESS as a decision problem](mpm-open-shop-two-machines-unit-chains-t.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MPM OPEN SHOP OMPM2|chains;p_ij=1|ΣT_i belongs to NP](mpm-open-shop-two-machines-unit-chains-t-2-2.md)
- [SAT reduces to MPM OPEN SHOP OMPM2|chains;p_ij=1|ΣT_i](sat-dec-poly-many-one-red-mpm-open-shop-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in scheduling complexity", European Journal of Operational Research 149(2) (2003), 355-376, doi:10.1016/S0377-2217(02)00767-1 (the full text was not available).
- J. Y.-T. Leung and G. H. Young, "Minimizing total tardiness on a single machine with precedence constraints", ORSA Journal on Computing 2 (1990), 346-352, doi:10.1287/ijoc.2.4.346 (`1|chains, p_j = 1|ΣT_j`).
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (the MPM open-shop model).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Shop problems with multipurpose machines" (`OMPM2|chains;p_ij=1|ΣT_i`, minimal NP-hard in the strong sense, credited to Timkovsky (2003)) and class "Open-shop problems without preemption" (the special case `O2|p_ij=1;chains|ΣT_i`, minimal NP-hard in the strong sense, credited to Timkovsky (2003)).
