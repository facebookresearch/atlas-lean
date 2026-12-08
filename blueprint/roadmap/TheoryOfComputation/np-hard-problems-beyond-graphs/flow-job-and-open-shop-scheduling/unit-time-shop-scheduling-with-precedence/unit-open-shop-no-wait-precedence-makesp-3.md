# UNIT-TIME NO-WAIT OPEN SHOP WITH PRECEDENCE, MAKESPAN is NP-complete

The decision problem UNIT-TIME NO-WAIT OPEN SHOP WITH PRECEDENCE, MAKESPAN belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|Cmax belongs to NP](unit-open-shop-no-wait-precedence-makesp-3-2.md), and [SAT reduces to NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|Cmax](sat-dec-poly-many-one-red-unit-open-shop-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [UNIT-TIME NO-WAIT OPEN SHOP WITH PRECEDENCE, MAKESPAN as a decision problem](unit-open-shop-no-wait-precedence-makesp-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|Cmax belongs to NP](unit-open-shop-no-wait-precedence-makesp-3-2.md)
- [SAT reduces to NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|Cmax](sat-dec-poly-many-one-red-unit-open-shop-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, classification tables (class "Open-shop problems with no-wait", minimal NP-hard entry `O | p_ij = 1; prec; no-wait | C_max`, NP-hard in the strong sense, credited to Ullman (1975)).
- J. D. Ullman, "NP-complete scheduling problems", Journal of Computer and System Sciences 10 (1975), 384-393, doi:10.1016/S0022-0000(75)80008-0.
