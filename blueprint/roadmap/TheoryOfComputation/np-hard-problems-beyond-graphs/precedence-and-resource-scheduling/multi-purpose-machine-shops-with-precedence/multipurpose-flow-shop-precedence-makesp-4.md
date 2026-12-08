# MULTI-PURPOSE MACHINE FLOW SHOP WITH PRECEDENCE, MAKESPAN is NP-complete

The decision problem MULTI-PURPOSE MACHINE FLOW SHOP WITH PRECEDENCE, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`FMPM|prec; p_ij = 1|C_max` belongs to NP](multipurpose-flow-shop-precedence-makesp-4-2.md), and [SAT reduces to `FMPM|prec; p_ij = 1|C_max`](sat-dec-poly-many-one-red-multipurpose-f.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MULTI-PURPOSE MACHINE FLOW SHOP WITH PRECEDENCE, MAKESPAN as a decision problem](multipurpose-flow-shop-precedence-makesp-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`FMPM|prec; p_ij = 1|C_max` belongs to NP](multipurpose-flow-shop-precedence-makesp-4-2.md)
- [SAT reduces to `FMPM|prec; p_ij = 1|C_max`](sat-dec-poly-many-one-red-multipurpose-f.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007): Section 1.3 (precedence relations), Chapter 10 (the MPM flow-shop model) and Table 5.3 (`P|p_i = 1; prec|C_max` is NP-hard, Ullman).
- J. D. Ullman, "NP-complete scheduling problems", Journal of Computer and System Sciences 10 (1975), 384-393, doi:10.1016/S0022-0000(75)80008-0.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multipurpose machines", which lists `FMPM|prec; p_ij = 1|C_max` as strongly NP-hard with the attribution to Ullman (1975).
